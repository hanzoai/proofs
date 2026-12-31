'use client'

import { useCallback, useEffect, useMemo, useRef, useState } from 'react'
import { Download, Play, Pause, RotateCcw, Upload } from 'lucide-react'
import {
  COMPARE_PRESETS,
  GRID3_CELLS,
  MODEL_CATALOG,
  SATORI_FINGERPRINT_SCHEMA,
  findModelById,
  parseImportedFingerprint,
  resolveLayerDescriptor,
  type ResolvedLayerDescriptor,
} from '@/lib/modelDescriptors'
import {
  DEFAULT_SATORI_MODULES,
  DEFAULT_SATORI_PARAMS,
  SATORI_SLIDER_DEFS,
  SatoriWebGLRenderer,
  getPresetPatch,
  type SatoriModuleConfig,
  type SatoriShaderParams,
  type SatoriVisualPreset,
  type TileDrawSpec,
} from '@/lib/satoriWitnessShader'

export type ExplorerMode = 'single' | 'split' | 'grid2' | 'grid3'

export interface SatoriWitnessExplorerProps {
  /** Initial visual state matching Lee's 4 iconic stages (1..4). Defaults to 3 (Witness Field). */
  initialPreset?: SatoriVisualPreset
  /** Initial inspection mode. Defaults to 'single'. */
  initialMode?: ExplorerMode
  /** Optional height class for embedding inside /witness or /v1/zoo RSI app. */
  heightClassName?: string
  /** Optional className wrapper override. */
  className?: string
}

const FAMILIES = Array.from(new Set(MODEL_CATALOG.map((m) => m.family)))

export function SatoriWitnessExplorer({
  initialPreset = 3,
  initialMode = 'single',
  heightClassName = 'h-[calc(100svh-68px)] min-h-[720px]',
  className = '',
}: SatoriWitnessExplorerProps) {
  const [mode, setMode] = useState<ExplorerMode>(initialMode)
  const [activePreset, setActivePreset] = useState<SatoriVisualPreset>(initialPreset)
  const [modelIdx, setModelIdx] = useState<number>(0)
  const [regimeId, setRegimeId] = useState<string>('bf16-ple-on')
  const [layer, setLayer] = useState<number>(2)
  const [comparePresetId, setComparePresetId] = useState<string>('zen7-ple')
  const [splitRatio, setSplitRatio] = useState<number>(0.5)
  const [dragMode, setDragMode] = useState<'vortex' | 'pan'>('vortex')
  const [animate, setAnimate] = useState<boolean>(false)
  const [customFingerprint, setCustomFingerprint] = useState<ResolvedLayerDescriptor | null>(null)
  const [modules, setModules] = useState<SatoriModuleConfig[]>(() =>
    DEFAULT_SATORI_MODULES.map((m) => ({ ...m }))
  )
  const [params, setParams] = useState<SatoriShaderParams>(() => ({ ...DEFAULT_SATORI_PARAMS }))
  const [vortexCenter, setVortexCenter] = useState<[number, number]>([0, 0])
  const [backendLabel, setBackendLabel] = useState<string>('WebGL2 · 60fps')
  const [fpsText, setFpsText] = useState<string>('60.0 fps · WebGL2 GLSL ES 3.00')
  const [isWebGL2, setIsWebGL2] = useState<boolean>(true)

  // JSON Import Modal state
  const [modalOpen, setModalOpen] = useState<boolean>(false)
  const [jsonInput, setJsonInput] = useState<string>('')
  const [jsonError, setJsonError] = useState<string>('')

  const viewportRef = useRef<HTMLDivElement | null>(null)
  const canvasRef = useRef<HTMLCanvasElement | null>(null)
  const rendererRef = useRef<SatoriWebGLRenderer | null>(null)
  const dragCanvasRef = useRef<{ active: boolean; x: number; y: number }>({
    active: false,
    x: 0,
    y: 0,
  })
  const dragSplitRef = useRef<boolean>(false)
  const timeRef = useRef<number>(0)

  const currentModel = MODEL_CATALOG[modelIdx] ?? MODEL_CATALOG[0]

  const activeDescriptor = useMemo(
    () => resolveLayerDescriptor(currentModel, regimeId, layer, customFingerprint),
    [currentModel, regimeId, layer, customFingerprint]
  )

  const activeComparePreset = useMemo(
    () => COMPARE_PRESETS.find((p) => p.id === comparePresetId) ?? COMPARE_PRESETS[0],
    [comparePresetId]
  )

  const splitDescriptors = useMemo(() => {
    const [a, b] = activeComparePreset.split
    return [
      resolveLayerDescriptor(findModelById(a.modelId), a.regimeId, a.layer),
      resolveLayerDescriptor(findModelById(b.modelId), b.regimeId, b.layer),
    ] as const
  }, [activeComparePreset])

  const gridDescriptors = useMemo(() => {
    const specs = mode === 'grid3' ? GRID3_CELLS : activeComparePreset.grid2
    return specs.map((spec) => ({
      spec,
      desc: resolveLayerDescriptor(findModelById(spec.modelId), spec.regimeId, spec.layer),
    }))
  }, [mode, activeComparePreset])

  const applyPreset = useCallback((preset: SatoriVisualPreset) => {
    const patch = getPresetPatch(preset)
    setActivePreset(preset)
    setParams((prev) => ({ ...prev, ...patch.params }))
    setVortexCenter(patch.vortexCenter)
    setModules((prev) =>
      prev.map((m) => (patch.moduleOverrides[m.id] ? { ...m, ...patch.moduleOverrides[m.id] } : m))
    )
  }, [])

  // Apply initial preset on mount
  useEffect(() => {
    applyPreset(initialPreset)
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [])

  // Sync model/layer descriptor seed & flow defaults into sliders when selection changes
  useEffect(() => {
    setParams((prev) => ({
      ...prev,
      seedX: activeDescriptor.seed[0],
      seedY: activeDescriptor.seed[1],
      juliaMix: activeDescriptor.juliaMix,
      baseFlowAngle: activeDescriptor.flowAngle,
    }))
  }, [activeDescriptor])

  // Latest render snapshot ref for zero-rebind 60fps RAF loop
  const renderStateRef = useRef({
    mode,
    params,
    modules,
    vortexCenter,
    animate,
    splitRatio,
    activeDescriptor,
    splitDescriptors,
    gridDescriptors,
  })
  renderStateRef.current = {
    mode,
    params,
    modules,
    vortexCenter,
    animate,
    splitRatio,
    activeDescriptor,
    splitDescriptors,
    gridDescriptors,
  }

  // Initialize WebGL2 engine + 60fps RAF loop
  useEffect(() => {
    const canvas = canvasRef.current
    const wrap = viewportRef.current
    if (!canvas || !wrap) return

    const renderer = new SatoriWebGLRenderer(canvas)
    rendererRef.current = renderer
    setIsWebGL2(renderer.isWebGL2)
    if (!renderer.isWebGL2) {
      setBackendLabel('Canvas 2D Fallback')
      setFpsText('Canvas 2D Fallback (WebGL2 unavailable)')
    }

    let rafId = 0
    let lastTs = performance.now()
    let fpsTimer = performance.now()
    let frames = 0

    const loop = (ts: number) => {
      const dt = Math.min((ts - lastTs) / 1000, 0.1)
      lastTs = ts

      const st = renderStateRef.current
      if (st.animate) {
        timeRef.current += dt
      }

      const rect = wrap.getBoundingClientRect()
      if (rect.width > 0 && rect.height > 0) {
        renderer.resize(rect.width, rect.height, st.params.renderScale)
        const W = canvas.width
        const H = canvas.height
        const tiles: TileDrawSpec[] = []

        if (st.mode === 'single') {
          tiles.push({
            scissor: [0, 0, W, H],
            viewport: [0, 0, W, H],
            descriptor: st.activeDescriptor,
            useDescriptorOverrides: false,
          })
        } else if (st.mode === 'split') {
          const splitPx = Math.floor(W * st.splitRatio)
          tiles.push({
            scissor: [0, 0, splitPx, H],
            viewport: [0, 0, W, H],
            descriptor: st.splitDescriptors[0],
            useDescriptorOverrides: true,
          })
          tiles.push({
            scissor: [splitPx, 0, W - splitPx, H],
            viewport: [0, 0, W, H],
            descriptor: st.splitDescriptors[1],
            useDescriptorOverrides: true,
          })
        } else {
          const cols = st.mode === 'grid3' ? 3 : 2
          const cellW = Math.floor(W / cols)
          const cellH = Math.floor(H / cols)
          st.gridDescriptors.forEach((item, idx) => {
            const col = idx % cols
            const rowTop = Math.floor(idx / cols)
            const rowGl = cols - 1 - rowTop
            const x0 = col * cellW
            const y0 = rowGl * cellH
            const w = col === cols - 1 ? W - x0 : cellW
            const h = rowGl === cols - 1 ? H - y0 : cellH
            tiles.push({
              scissor: [x0, y0, w, h],
              viewport: [x0, y0, w, h],
              descriptor: item.desc,
              useDescriptorOverrides: true,
            })
          })
        }

        renderer.render(tiles, st.params, st.modules, st.vortexCenter, timeRef.current)
      }

      frames += 1
      if (ts - fpsTimer >= 500) {
        const fps = (frames * 1000) / (ts - fpsTimer)
        if (renderer.isWebGL2) {
          setBackendLabel(`WebGL2 · ${Math.round(fps)}fps`)
          setFpsText(`${fps.toFixed(1)} fps · WebGL2 GLSL ES 3.00`)
        }
        frames = 0
        fpsTimer = ts
      }

      rafId = requestAnimationFrame(loop)
    }

    rafId = requestAnimationFrame(loop)
    return () => {
      cancelAnimationFrame(rafId)
      renderer.dispose()
      rendererRef.current = null
    }
  }, [])

  // Pointer interactions on canvas (drag vortex / pan, wheel zoom)
  const handleCanvasPointerDown = (e: React.PointerEvent<HTMLCanvasElement>) => {
    if (mode === 'grid2' || mode === 'grid3') return
    dragCanvasRef.current = { active: true, x: e.clientX, y: e.clientY }
    e.currentTarget.setPointerCapture(e.pointerId)
    if (dragMode === 'vortex') {
      const rect = e.currentTarget.getBoundingClientRect()
      const nx =
        ((e.clientX - rect.left) / rect.width - 0.5) *
          (rect.width / rect.height) *
          (2.55 / params.zoom) +
        params.panX
      const ny =
        (0.5 - (e.clientY - rect.top) / rect.height) * (2.55 / params.zoom) + params.panY
      setVortexCenter([nx, ny])
    }
  }

  const handleCanvasPointerMove = (e: React.PointerEvent<HTMLCanvasElement>) => {
    if (!dragCanvasRef.current.active) return
    const dx = e.clientX - dragCanvasRef.current.x
    const dy = e.clientY - dragCanvasRef.current.y
    dragCanvasRef.current.x = e.clientX
    dragCanvasRef.current.y = e.clientY
    const rect = e.currentTarget.getBoundingClientRect()

    if (dragMode === 'vortex') {
      setParams((prev) => ({
        ...prev,
        vortexStrength: Math.max(-2.2, Math.min(2.2, prev.vortexStrength + dx * 0.008 - dy * 0.004)),
      }))
      const nx =
        ((e.clientX - rect.left) / rect.width - 0.5) *
          (rect.width / rect.height) *
          (2.55 / params.zoom) +
        params.panX
      const ny =
        (0.5 - (e.clientY - rect.top) / rect.height) * (2.55 / params.zoom) + params.panY
      setVortexCenter([nx * 0.65, ny * 0.65])
    } else {
      const scale = 2.55 / Math.max(params.zoom, 0.25)
      setParams((prev) => ({
        ...prev,
        panX: Math.max(-1.2, Math.min(1.2, prev.panX - (dx / rect.height) * scale)),
        panY: Math.max(-1.0, Math.min(1.0, prev.panY + (dy / rect.height) * scale)),
      }))
    }
  }

  const handleCanvasPointerUp = () => {
    dragCanvasRef.current.active = false
  }

  const handleCanvasWheel = (e: React.WheelEvent<HTMLCanvasElement>) => {
    e.preventDefault()
    const factor = e.deltaY < 0 ? 1.07 : 0.93
    setParams((prev) => ({
      ...prev,
      zoom: Math.max(0.45, Math.min(3.2, prev.zoom * factor)),
    }))
  }

  const handleModelChange = (nextIdx: number) => {
    const m = MODEL_CATALOG[nextIdx] ?? MODEL_CATALOG[0]
    const firstRegime = Object.keys(m.regimes)[0]
    setModelIdx(nextIdx)
    setRegimeId(firstRegime)
    setLayer(m.hasPle && m.pleLayer >= 0 ? m.pleLayer : Math.min(layer, m.layers - 1))
    setCustomFingerprint(null)
  }

  const handleExportJson = () => {
    const payload: ResolvedLayerDescriptor = {
      ...activeDescriptor,
      seed: [params.seedX, params.seedY],
      juliaMix: params.juliaMix,
      flowAngle: params.baseFlowAngle,
    }
    const blob = new Blob([JSON.stringify(payload, null, 2) + '\n'], { type: 'application/json' })
    const url = URL.createObjectURL(blob)
    const a = document.createElement('a')
    a.href = url
    a.download = `${payload.modelId.replace(/[^a-z0-9_-]/gi, '_')}_L${payload.layer}.satori.json`
    a.click()
    URL.revokeObjectURL(url)
  }

  const handleApplyJson = () => {
    try {
      const parsed = parseImportedFingerprint(jsonInput)
      setCustomFingerprint(parsed)
      setMode('single')
      setModalOpen(false)
      setJsonError('')
    } catch (err) {
      setJsonError(err instanceof Error ? err.message : String(err))
    }
  }

  const handleFileUpload = (e: React.ChangeEvent<HTMLInputElement>) => {
    const file = e.target.files?.[0]
    if (!file) return
    const reader = new FileReader()
    reader.onload = () => setJsonInput(String(reader.result ?? ''))
    reader.readAsText(file)
  }

  const handleReset = () => {
    setCustomFingerprint(null)
    setVortexCenter([0, 0])
    setParams((prev) => ({
      ...prev,
      panX: 0,
      panY: 0,
      vortexStrength: 0,
      degeneracyBias: 0,
    }))
    applyPreset(activePreset)
  }

  const layerTotalDenom = Math.max(1, currentModel.layers - 1)

  return (
    <div
      className={`flex flex-col w-full bg-[#040508] text-[#e6f0fa] border border-cyan-500/20 rounded-xl overflow-hidden select-none shadow-2xl ${heightClassName} ${className}`}
    >
      {/* TOP BAR */}
      <div className="flex flex-wrap items-center justify-between gap-2 px-3 py-2 bg-gradient-to-b from-[#0b0f18] to-[#070a10] border-b border-cyan-400/20">
        <div className="flex flex-wrap items-center gap-2">
          <div className="flex items-center gap-2 font-mono text-xs font-bold tracking-wider text-white">
            <span className="w-2 h-2 rounded-full bg-[#19ff8c] shadow-[0_0_10px_#19ff8c]" />
            <span>SATORI WITNESS EXPLORER</span>
          </div>
          <span
            className={`font-mono text-[10px] px-1.5 py-0.5 rounded border ${
              isWebGL2
                ? 'border-cyan-400/30 bg-cyan-400/10 text-cyan-300'
                : 'border-amber-400/40 bg-amber-400/10 text-amber-300'
            }`}
          >
            {backendLabel}
          </span>
          <span
            className={`font-mono text-[10px] px-1.5 py-0.5 rounded border ${
              customFingerprint
                ? 'border-emerald-400/40 bg-emerald-400/10 text-emerald-300'
                : 'border-amber-400/35 bg-amber-400/10 text-amber-300'
            }`}
          >
            {customFingerprint
              ? 'Live Imported Fingerprint JSON'
              : 'Calibrated Architectural Telemetry'}
          </span>
        </div>

        {/* MODE & 4-STATE PRESETS */}
        <div className="flex flex-wrap items-center gap-1.5">
          {(
            [
              ['single', 'Per-Model / Layer'],
              ['split', 'Split A/B Wipe'],
              ['grid2', '2×2 Uniform'],
              ['grid3', '3×3 Uniform'],
            ] as const
          ).map(([id, label]) => (
            <button
              key={id}
              type="button"
              onClick={() => setMode(id)}
              className={`font-mono text-[11px] px-2 py-1 rounded border transition-colors cursor-pointer ${
                mode === id
                  ? 'border-cyan-400 bg-cyan-400/15 text-cyan-300 shadow-[0_0_10px_rgba(34,230,255,0.2)]'
                  : 'border-slate-700/70 bg-[#0d1320] text-slate-300 hover:border-cyan-400/60 hover:text-white'
              }`}
            >
              {label}
            </button>
          ))}

          <span className="w-px h-4 bg-slate-700/60 mx-0.5 hidden sm:inline-block" />

          {(
            [
              [1, '1: Base Julia', 'cyan'],
              [2, '2: Hypergeometry', 'cyan'],
              [3, '3: Witness Field', 'emerald'],
              [4, '4: Ribbons + Vortex', 'pink'],
            ] as const
          ).map(([num, label, accent]) => {
            const active = activePreset === num
            const activeCls =
              accent === 'emerald'
                ? 'border-emerald-400 bg-emerald-400/15 text-emerald-300'
                : accent === 'pink'
                  ? 'border-pink-400 bg-pink-400/15 text-pink-300'
                  : 'border-cyan-400 bg-cyan-400/15 text-cyan-300'
            return (
              <button
                key={num}
                type="button"
                onClick={() => applyPreset(num)}
                className={`font-mono text-[11px] px-2 py-1 rounded border transition-colors cursor-pointer ${
                  active
                    ? activeCls
                    : 'border-slate-700/70 bg-[#0d1320] text-slate-300 hover:border-cyan-400/60 hover:text-white'
                }`}
              >
                {label}
              </button>
            )
          })}
        </div>

        {/* MODEL SELECTORS & ACTIONS */}
        <div className="flex flex-wrap items-center gap-1.5">
          {mode === 'single' && (
            <>
              <select
                aria-label="Primary Model"
                value={modelIdx}
                onChange={(e) => handleModelChange(Number(e.target.value))}
                className="font-mono text-[11px] px-2 py-1 rounded border border-cyan-400/30 bg-[#0a101b] text-slate-200 max-w-[210px] outline-none focus:border-cyan-400"
              >
                {FAMILIES.map((fam) => (
                  <optgroup key={fam} label={fam}>
                    {MODEL_CATALOG.map((m, i) =>
                      m.family === fam ? (
                        <option key={m.id} value={i}>
                          {m.name}
                        </option>
                      ) : null
                    )}
                  </optgroup>
                ))}
              </select>

              <select
                aria-label="Quantization or Regime"
                value={regimeId}
                onChange={(e) => {
                  setRegimeId(e.target.value)
                  setCustomFingerprint(null)
                }}
                className="font-mono text-[11px] px-2 py-1 rounded border border-cyan-400/30 bg-[#0a101b] text-slate-200 max-w-[240px] outline-none focus:border-cyan-400"
              >
                {Object.entries(currentModel.regimes).map(([k, spec]) => (
                  <option key={k} value={k}>
                    {spec.label}
                  </option>
                ))}
              </select>
            </>
          )}

          {(mode === 'split' || mode === 'grid2') && (
            <select
              aria-label="Uniform Compare Preset"
              value={comparePresetId}
              onChange={(e) => setComparePresetId(e.target.value)}
              className="font-mono text-[11px] px-2 py-1 rounded border border-cyan-400/30 bg-[#0a101b] text-slate-200 max-w-[260px] outline-none focus:border-cyan-400"
            >
              {COMPARE_PRESETS.map((p) => (
                <option key={p.id} value={p.id}>
                  {p.label}
                </option>
              ))}
            </select>
          )}

          <button
            type="button"
            onClick={() => setDragMode((d) => (d === 'vortex' ? 'pan' : 'vortex'))}
            className="font-mono text-[11px] px-2 py-1 rounded border border-slate-700/70 bg-[#0d1320] text-slate-300 hover:border-cyan-400 hover:text-white cursor-pointer"
          >
            Drag: {dragMode === 'vortex' ? 'Vortex' : 'Pan'}
          </button>

          <button
            type="button"
            onClick={() => setAnimate((a) => !a)}
            className={`inline-flex items-center gap-1 font-mono text-[11px] px-2 py-1 rounded border cursor-pointer ${
              animate
                ? 'border-cyan-400 bg-cyan-400/15 text-cyan-300'
                : 'border-slate-700/70 bg-[#0d1320] text-slate-300 hover:border-cyan-400 hover:text-white'
            }`}
          >
            {animate ? <Pause className="w-3 h-3" /> : <Play className="w-3 h-3" />}
            {animate ? 'Anim: ON' : 'Anim: OFF'}
          </button>

          <button
            type="button"
            onClick={() => {
              setJsonError('')
              setModalOpen(true)
            }}
            className="inline-flex items-center gap-1 font-mono text-[11px] px-2 py-1 rounded border border-slate-700/70 bg-[#0d1320] text-slate-300 hover:border-cyan-400 hover:text-white cursor-pointer"
          >
            <Upload className="w-3 h-3" />
            Load JSON
          </button>

          <button
            type="button"
            onClick={handleExportJson}
            className="inline-flex items-center gap-1 font-mono text-[11px] px-2 py-1 rounded border border-slate-700/70 bg-[#0d1320] text-slate-300 hover:border-cyan-400 hover:text-white cursor-pointer"
          >
            <Download className="w-3 h-3" />
            Export
          </button>

          <button
            type="button"
            onClick={handleReset}
            className="inline-flex items-center gap-1 font-mono text-[11px] px-2 py-1 rounded border border-slate-700/70 bg-[#0d1320] text-slate-300 hover:border-cyan-400 hover:text-white cursor-pointer"
          >
            <RotateCcw className="w-3 h-3" />
            Reset
          </button>
        </div>
      </div>

      {/* MAIN WEBGL2 VIEWPORT */}
      <div ref={viewportRef} className="relative flex-1 min-h-[260px] bg-black overflow-hidden">
        <canvas
          ref={canvasRef}
          onPointerDown={handleCanvasPointerDown}
          onPointerMove={handleCanvasPointerMove}
          onPointerUp={handleCanvasPointerUp}
          onWheel={handleCanvasWheel}
          className="block w-full h-full cursor-crosshair touch-none"
        />

        {/* HUD TELEMETRY OVERLAY */}
        <div className="absolute top-2.5 left-3 right-3 flex justify-between items-start gap-2 pointer-events-none z-10">
          <div className="bg-[#04070d]/75 backdrop-blur-md border border-cyan-400/25 rounded-md px-2.5 py-1.5 font-mono text-[10.5px] leading-snug max-w-md pointer-events-auto">
            {mode === 'single' ? (
              <>
                <div className="flex flex-wrap items-center gap-1.5 font-bold text-white">
                  <span>{activeDescriptor.modelName}</span>
                  <span
                    className={`text-[10px] ${
                      activeDescriptor.status === 'warn' ? 'text-rose-400' : 'text-emerald-400'
                    }`}
                  >
                    [{activeDescriptor.regimeLabel}]
                  </span>
                </div>
                <div className="text-[10px] text-slate-400">
                  {activeDescriptor.modelId} · {activeDescriptor.layerRole} · δ(zero-div)=
                  {activeDescriptor.degeneracy.toFixed(2)}
                </div>
                <div
                  className={`text-[10px] ${
                    activeDescriptor.status === 'warn' ? 'text-rose-300' : 'text-slate-400'
                  }`}
                >
                  {activeDescriptor.note}
                </div>
              </>
            ) : mode === 'split' ? (
              <>
                <div className="font-bold text-white">UNIFORM SPLIT A/B WIPE</div>
                <div className="text-[10px] text-slate-400">
                  All shader controls locked uniformly · differences strictly reflect weight/residual
                  geometry
                </div>
              </>
            ) : (
              <>
                <div className="font-bold text-white">
                  UNIFORM {mode === 'grid3' ? '3×3' : '2×2'} CROSS-MODEL MATRIX
                </div>
                <div className="text-[10px] text-slate-400">
                  Uniform chroma, zoom, angle, witness gain &amp; modules across all tiles · click a
                  tile to inspect
                </div>
              </>
            )}
          </div>

          <div className="hidden sm:block bg-[#04070d]/75 backdrop-blur-md border border-cyan-400/25 rounded-md px-2.5 py-1.5 font-mono text-[10.5px] leading-snug text-right">
            <div className="font-bold text-white">Cl(4,1) · Cayley–Dickson · D(E(x),W(x)) = x</div>
            <div className="text-[10px] text-emerald-300/90">
              82/354 Lean 4.14.0 · 48 Z3 5.5.0 · 100-node Graph · ZIP-0903..0909 · HIP-1518..1521
            </div>
            <div className="text-[10px] text-slate-400">{fpsText}</div>
            <div className="text-[10px] text-slate-400">
              {dragMode === 'vortex'
                ? 'Drag canvas to warp vortex · Scroll to zoom'
                : 'Drag canvas to pan · Scroll to zoom'}
            </div>
          </div>
        </div>

        {/* SPLIT A/B LABELS & DRAGGABLE DIVIDER */}
        {mode === 'split' && (
          <>
            <div className="absolute top-[82px] left-3 right-3 flex justify-between gap-2 pointer-events-none z-10">
              <div className="bg-[#040810]/85 border border-cyan-400/50 rounded px-2 py-1 font-mono text-[10.5px] text-white">
                <strong className="text-cyan-300">A:</strong> {splitDescriptors[0].modelName} ·{' '}
                {splitDescriptors[0].regimeLabel} (L{splitDescriptors[0].layer}, δ=
                {splitDescriptors[0].degeneracy.toFixed(2)})
              </div>
              <div className="bg-[#040810]/85 border border-pink-400/55 rounded px-2 py-1 font-mono text-[10.5px] text-white">
                <strong className="text-pink-400">B:</strong> {splitDescriptors[1].modelName} ·{' '}
                {splitDescriptors[1].regimeLabel} (L{splitDescriptors[1].layer}, δ=
                {splitDescriptors[1].degeneracy.toFixed(2)})
              </div>
            </div>

            <div
              role="separator"
              aria-orientation="vertical"
              aria-label="Drag A/B comparison wipe"
              style={{ left: `${splitRatio * 100}%` }}
              onPointerDown={(e) => {
                dragSplitRef.current = true
                e.currentTarget.setPointerCapture(e.pointerId)
              }}
              onPointerMove={(e) => {
                if (!dragSplitRef.current || !viewportRef.current) return
                const rect = viewportRef.current.getBoundingClientRect()
                setSplitRatio(Math.max(0.08, Math.min(0.92, (e.clientX - rect.left) / rect.width)))
              }}
              onPointerUp={() => {
                dragSplitRef.current = false
              }}
              className="absolute top-0 bottom-0 w-0.5 bg-cyan-300 shadow-[0_0_12px_#22e6ff] cursor-ew-resize z-20"
            >
              <div className="absolute top-1/2 left-1/2 -translate-x-1/2 -translate-y-1/2 w-7 h-10 rounded-full bg-[#060a12]/95 border border-cyan-300 text-cyan-300 font-mono text-[10px] flex items-center justify-center shadow-[0_0_14px_rgba(34,230,255,0.45)]">
                A|B
              </div>
            </div>
          </>
        )}

        {/* MATRIX GRID OVERLAY */}
        {(mode === 'grid2' || mode === 'grid3') && (
          <div
            className="absolute inset-0 grid z-10"
            style={{
              gridTemplateColumns: `repeat(${mode === 'grid3' ? 3 : 2}, 1fr)`,
              gridTemplateRows: `repeat(${mode === 'grid3' ? 3 : 2}, 1fr)`,
            }}
          >
            {gridDescriptors.map(({ spec, desc }, i) => (
              <button
                key={`${spec.modelId}-${spec.regimeId}-${i}`}
                type="button"
                onClick={() => {
                  const idx = Math.max(
                    0,
                    MODEL_CATALOG.findIndex((m) => m.id === spec.modelId)
                  )
                  setModelIdx(idx)
                  setRegimeId(spec.regimeId)
                  setLayer(spec.layer)
                  setCustomFingerprint(null)
                  setMode('single')
                }}
                className="border border-cyan-400/25 hover:border-cyan-300 p-2 flex flex-col justify-between text-left transition-colors cursor-pointer bg-transparent"
              >
                <div className="self-start bg-[#04070e]/80 border border-cyan-400/30 rounded px-1.5 py-0.5 font-mono text-[10px]">
                  <div
                    className={`font-semibold ${
                      desc.status === 'warn' ? 'text-rose-400' : 'text-white'
                    }`}
                  >
                    {desc.modelName}
                  </div>
                  <div className="text-[9px] text-slate-400">
                    {desc.regimeLabel} · L{desc.layer}
                  </div>
                </div>
                <div className="self-end bg-[#04070e]/75 rounded px-1.5 py-0.5 font-mono text-[9.5px] text-slate-400">
                  δ={desc.degeneracy.toFixed(2)} · inspect
                </div>
              </button>
            ))}
          </div>
        )}

        {/* PER-LAYER SCRUBBER (SINGLE MODE) */}
        {mode === 'single' && (
          <div className="absolute bottom-2 left-3 right-3 flex flex-wrap items-center gap-2.5 bg-[#05080f]/85 backdrop-blur-md border border-cyan-400/25 rounded-md px-2.5 py-1.5 font-mono text-[10.5px] z-10">
            <span className="text-white font-bold min-w-[74px]">
              Layer L{layer}/{currentModel.layers - 1}
            </span>
            <div className="flex-1 min-w-[160px] flex flex-col gap-1">
              <div className="relative h-1.5 rounded bg-slate-800/80 overflow-hidden">
                {currentModel.moeRange && (
                  <div
                    className="absolute inset-y-0 bg-cyan-400/45"
                    style={{
                      left: `${(currentModel.moeRange[0] / layerTotalDenom) * 100}%`,
                      width: `${
                        ((currentModel.moeRange[1] - currentModel.moeRange[0]) / layerTotalDenom) *
                        100
                      }%`,
                    }}
                  />
                )}
                {currentModel.skuDenseRange && (
                  <div
                    className="absolute inset-y-0 bg-pink-500/70"
                    style={{
                      left: `${(currentModel.skuDenseRange[0] / layerTotalDenom) * 100}%`,
                      width: `${
                        ((currentModel.skuDenseRange[1] - currentModel.skuDenseRange[0]) /
                          layerTotalDenom) *
                        100
                      }%`,
                    }}
                  />
                )}
                {currentModel.hasPle && currentModel.pleLayer >= 0 && (
                  <div
                    className="absolute inset-y-0 bg-amber-300 shadow-[0_0_6px_#ffd84d]"
                    style={{
                      left: `${(currentModel.pleLayer / layerTotalDenom) * 100}%`,
                      width: '3.2%',
                    }}
                  />
                )}
              </div>
              <input
                type="range"
                min={0}
                max={currentModel.layers - 1}
                step={1}
                value={layer}
                aria-label="Inspect model layer"
                onChange={(e) => {
                  setLayer(Number(e.target.value))
                  setCustomFingerprint(null)
                }}
                className="w-full h-1 accent-cyan-400 cursor-pointer"
              />
            </div>
            <span className="text-cyan-300 text-[10px] min-w-[200px]">
              {activeDescriptor.layerRole}
            </span>
            {(currentModel.hasPle || currentModel.moeRange) && (
              <div className="hidden lg:flex items-center gap-2.5 text-[9.5px] text-slate-400">
                <span className="text-amber-300">■ L2 PLE</span>
                <span className="text-cyan-300">■ L16..39 Shared MoE (91%)</span>
                <span className="text-pink-400">■ L24..35 SKU Dense (57)</span>
              </div>
            )}
          </div>
        )}
      </div>

      {/* SLEEK ULTRA-DARK SYNTH/SHADER CONSOLE */}
      <div className="bg-gradient-to-b from-[#070a11] to-[#04060a] border-t border-cyan-400/35 px-3 py-2 flex flex-col gap-2">
        {/* 9 NUMBERED MODULES (01:..09:) */}
        <div className="grid grid-cols-3 lg:grid-cols-9 gap-1.5">
          {modules.map((mod, idx) => {
            const isWitness = idx === 8
            const ledColor =
              mod.led === 'emerald'
                ? 'bg-[#19ff8c] shadow-[0_0_9px_#19ff8c]'
                : mod.led === 'pink'
                  ? 'bg-[#ff38c8] shadow-[0_0_8px_#ff38c8]'
                  : mod.led === 'white'
                    ? 'bg-slate-50 shadow-[0_0_8px_#ffffff]'
                    : 'bg-[#22e6ff] shadow-[0_0_8px_#22e6ff]'

            return (
              <div
                key={mod.code}
                className={`flex flex-col gap-1 px-1.5 py-1 rounded border transition-colors ${
                  isWitness && mod.enabled
                    ? 'border-emerald-400/75 bg-emerald-950/35 shadow-[0_0_12px_rgba(25,255,140,0.16)]'
                    : mod.enabled
                      ? 'border-cyan-400/40 bg-[#0a0f19]'
                      : 'border-slate-800 bg-[#080c14]'
                }`}
              >
                <button
                  type="button"
                  onClick={() =>
                    setModules((prev) =>
                      prev.map((item) =>
                        item.id === mod.id ? { ...item, enabled: !item.enabled } : item
                      )
                    )
                  }
                  className="flex items-center justify-between gap-1 text-left cursor-pointer"
                >
                  <span
                    className={`font-mono text-[9.5px] font-semibold truncate ${
                      mod.enabled ? 'text-white' : 'text-slate-400'
                    }`}
                  >
                    {mod.code} {mod.name}
                  </span>
                  <span
                    className={`w-2 h-2 rounded-full shrink-0 border border-white/20 ${
                      mod.enabled ? ledColor : 'bg-slate-800'
                    }`}
                  />
                </button>
                <input
                  type="range"
                  min={0}
                  max={1.2}
                  step={0.01}
                  value={mod.weight}
                  aria-label={`${mod.code} ${mod.name} weight`}
                  onChange={(e) => {
                    const val = parseFloat(e.target.value)
                    setModules((prev) =>
                      prev.map((item) =>
                        item.id === mod.id
                          ? { ...item, weight: val, enabled: val > 0.01 ? true : item.enabled }
                          : item
                      )
                    )
                  }}
                  className={`w-full h-1 cursor-pointer ${
                    isWitness ? 'accent-emerald-400' : 'accent-cyan-400'
                  }`}
                />
              </div>
            )
          })}
        </div>

        {/* 4 ROWS x 4 COLUMNS OF GLOWING CYAN SLIDERS */}
        <div className="grid grid-cols-2 lg:grid-cols-4 gap-x-3 gap-y-1.5">
          {SATORI_SLIDER_DEFS.map((def) => {
            const val = params[def.key]
            return (
              <div key={def.key} className="flex flex-col gap-0.5">
                <div className="flex items-center justify-between font-mono text-[10px] text-slate-400">
                  <span>{def.label}</span>
                  <span className={def.emerald ? 'text-emerald-300 font-semibold' : 'text-cyan-300 font-semibold'}>
                    {val.toFixed(def.step < 0.01 ? 3 : 2)}
                  </span>
                </div>
                <input
                  type="range"
                  min={def.min}
                  max={def.max}
                  step={def.step}
                  value={val}
                  aria-label={def.label}
                  onChange={(e) => {
                    const next = parseFloat(e.target.value)
                    setParams((prev) => ({ ...prev, [def.key]: next }))
                  }}
                  className={`w-full h-1 cursor-pointer ${
                    def.emerald ? 'accent-emerald-400' : 'accent-cyan-400'
                  }`}
                />
              </div>
            )
          })}
        </div>
      </div>

      {/* LOAD `gen satori fingerprint` JSON MODAL */}
      {modalOpen && (
        <div className="fixed inset-0 z-50 bg-black/80 flex items-center justify-center p-4">
          <div className="w-full max-w-2xl bg-[#0a0f18] border border-cyan-400/40 rounded-lg p-4 flex flex-col gap-3 font-mono">
            <div className="flex items-center justify-between">
              <strong className="text-sm text-white">
                Load <code>gen satori fingerprint</code> JSON
              </strong>
              <button
                type="button"
                onClick={() => setModalOpen(false)}
                className="text-xs px-2 py-1 rounded border border-slate-700 text-slate-300 hover:border-cyan-400 cursor-pointer"
              >
                Close
              </button>
            </div>
            <p className="text-[11px] text-slate-400 leading-relaxed">
              Upload or paste a <code>{SATORI_FINGERPRINT_SCHEMA}</code> descriptor generated from
              safetensors or GGUF weights to replace calibrated architectural telemetry with live
              tensor measurements.
            </p>
            <input
              type="file"
              accept=".json,application/json"
              onChange={handleFileUpload}
              className="text-xs text-slate-300"
            />
            <textarea
              value={jsonInput}
              onChange={(e) => setJsonInput(e.target.value)}
              placeholder={`{ "schema": "${SATORI_FINGERPRINT_SCHEMA}", "modelId": "zenlm/zen7-35b-a3b", ... }`}
              className="w-full h-52 bg-[#04070d] border border-cyan-400/25 rounded p-2.5 text-[11px] text-cyan-100 outline-none focus:border-cyan-400"
            />
            {jsonError && <div className="text-xs text-rose-400">{jsonError}</div>}
            <div className="flex justify-end gap-2">
              <button
                type="button"
                onClick={() =>
                  setJsonInput(
                    JSON.stringify(
                      { ...activeDescriptor, source: 'gen_satori_fingerprint_live' },
                      null,
                      2
                    )
                  )
                }
                className="text-xs px-2.5 py-1.5 rounded border border-slate-700 text-slate-300 hover:border-cyan-400 cursor-pointer"
              >
                Fill Sample Schema
              </button>
              <button
                type="button"
                onClick={handleApplyJson}
                className="text-xs px-3 py-1.5 rounded border border-cyan-400 bg-cyan-400/15 text-cyan-200 hover:bg-cyan-400/25 cursor-pointer"
              >
                Apply Fingerprint JSON
              </button>
            </div>
          </div>
        </div>
      )}
    </div>
  )
}
