/**
 * Calibrated Architectural & Telemetry Weight Descriptor Library for Satori Witness Explorer.
 *
 * Schema: "hanzo.satori.weight_fingerprint.v1"
 *
 * All built-in entries are explicitly labeled as calibrated architectural/telemetry
 * descriptors until replaced by a live safetensors/GGUF tensor fingerprint JSON emitted
 * by `gen satori fingerprint`.
 */

export const SATORI_FINGERPRINT_SCHEMA = 'hanzo.satori.weight_fingerprint.v1' as const

export type CgaGradeTuple = [number, number, number, number, number, number]

export interface ModelRegimeSpec {
  label: string
  seed: [number, number]
  juliaMix: number
  cgaGrades: CgaGradeTuple
  degeneracy: number
  flowAngle: number
  status: 'ok' | 'warn'
  note: string
}

export interface ModelCatalogEntry {
  id: string
  name: string
  family: string
  architecture: string
  layers: number
  hasPle: boolean
  pleLayer: number
  moeRange: [number, number] | null
  skuDenseRange: [number, number] | null
  regimes: Record<string, ModelRegimeSpec>
}

export interface ResolvedLayerDescriptor {
  schema: typeof SATORI_FINGERPRINT_SCHEMA
  source: 'calibrated_architectural_telemetry' | 'gen_satori_fingerprint_live'
  modelId: string
  modelName: string
  regimeId: string
  regimeLabel: string
  layer: number
  totalLayers: number
  layerRole: string
  seed: [number, number]
  juliaMix: number
  cgaGrades: CgaGradeTuple
  degeneracy: number
  flowAngle: number
  status: 'ok' | 'warn'
  note: string
}

export interface CompareCellSpec {
  modelId: string
  regimeId: string
  layer: number
}

export interface ComparePreset {
  id: string
  label: string
  split: [CompareCellSpec, CompareCellSpec]
  grid2: [CompareCellSpec, CompareCellSpec, CompareCellSpec, CompareCellSpec]
}

export const MODEL_CATALOG: ModelCatalogEntry[] = [
  {
    id: 'zenlm/zen7-35b-a3b',
    name: 'Zen 7 · 35B-A3B Base',
    family: 'Zen 7 Flagship',
    architecture: '56.82B total (20.50B PLE + 36.32B MoE+Vision) · 40 Layers',
    layers: 40,
    hasPle: true,
    pleLayer: 2,
    moeRange: [16, 39],
    skuDenseRange: [24, 35],
    regimes: {
      'bf16-ple-on': {
        label: 'BF16 Master (PLE ON)',
        seed: [-0.185, 0.018],
        juliaMix: 0.92,
        cgaGrades: [0.92, 0.88, 0.78, 0.64, 0.56, 0.42],
        degeneracy: 0.08,
        flowAngle: 0.0,
        status: 'ok',
        note: 'Canonical 16-bit BF16 master · ple_layer_ids=[2] · Shared L16..39 MoE intact',
      },
      'nvfp4-ple-on': {
        label: 'NVFP4 Blackwell (PLE ON)',
        seed: [-0.192, 0.024],
        juliaMix: 0.91,
        cgaGrades: [0.89, 0.85, 0.75, 0.61, 0.52, 0.39],
        degeneracy: 0.14,
        flowAngle: 0.08,
        status: 'ok',
        note: 'Fresh quantize-down from BF16 · ple_layer_ids=[2] · 12/12 hanzo-gate PASS',
      },
      'mini-ptq1-host-ple': {
        label: 'Mini PTQ1_0 GGUF (1.75 bpw) + Host PLE',
        seed: [-0.205, 0.032],
        juliaMix: 0.9,
        cgaGrades: [0.84, 0.79, 0.72, 0.58, 0.49, 0.36],
        degeneracy: 0.24,
        flowAngle: 0.14,
        status: 'ok',
        note: 'True Ternary PTQ1_0 (GGML 143, 10.35 GB core) + Host-RAM PLE-Q4_0 (0 GiB VRAM)',
      },
      'ple-off-collapse': {
        label: 'PLE OFF Zero-Shot Collapse (ple_layer_ids=[])',
        seed: [-0.34, 0.22],
        juliaMix: 0.86,
        cgaGrades: [0.32, 0.28, 0.95, 0.88, 0.96, 0.92],
        degeneracy: 0.88,
        flowAngle: 0.62,
        status: 'warn',
        note: 'BROKEN ALGEBRA: Stripping Layer-2 PLE zero-shot collapses L2..L39 into zero-divisor void',
      },
    },
  },
  {
    id: 'zenlm/zen7-35b-a3b-coder',
    name: 'Zen 7 · 35B-A3B Coder',
    family: 'Zen 7 Flagship',
    architecture: 'Shared L16..39 MoE + 57 Coder L24..35 Dense Projections',
    layers: 40,
    hasPle: true,
    pleLayer: 2,
    moeRange: [16, 39],
    skuDenseRange: [24, 35],
    regimes: {
      'bf16-ple-on': {
        label: 'BF16 Coder Master (PLE ON)',
        seed: [-0.165, 0.048],
        juliaMix: 0.93,
        cgaGrades: [0.95, 0.91, 0.82, 0.71, 0.5, 0.46],
        degeneracy: 0.07,
        flowAngle: 0.18,
        status: 'ok',
        note: 'Shared BF16 MoE backbone + fused Coder L24..35 dense projections',
      },
      'mlx-4bit': {
        label: 'MLX 4-bit (Apple Silicon, PLE ON)',
        seed: [-0.172, 0.052],
        juliaMix: 0.92,
        cgaGrades: [0.91, 0.87, 0.78, 0.66, 0.48, 0.42],
        degeneracy: 0.13,
        flowAngle: 0.22,
        status: 'ok',
        note: 'Quantized fresh from Coder canonical BF16 master',
      },
    },
  },
  {
    id: 'zenlm/zen7-35b-a3b-cyber',
    name: 'Zen 7 · 35B-A3B Cyber',
    family: 'Zen 7 Flagship',
    architecture: 'Shared L16..39 MoE + 57 Cyber L24..35 Dense Projections',
    layers: 40,
    hasPle: true,
    pleLayer: 2,
    moeRange: [16, 39],
    skuDenseRange: [24, 35],
    regimes: {
      'bf16-ple-on': {
        label: 'BF16 Cyber Master (PLE ON)',
        seed: [-0.215, -0.042],
        juliaMix: 0.93,
        cgaGrades: [0.88, 0.94, 0.86, 0.74, 0.62, 0.51],
        degeneracy: 0.09,
        flowAngle: -0.24,
        status: 'ok',
        note: 'Shared BF16 MoE backbone + fused Cyber L24..35 dense projections',
      },
      'nvfp4-ple-on': {
        label: 'NVFP4 Cyber (PLE ON)',
        seed: [-0.221, -0.046],
        juliaMix: 0.92,
        cgaGrades: [0.85, 0.9, 0.82, 0.7, 0.59, 0.47],
        degeneracy: 0.15,
        flowAngle: -0.2,
        status: 'ok',
        note: 'Blackwell NVFP4 quantized fresh from Cyber BF16 master',
      },
    },
  },
  {
    id: 'zenlm/zen6-9b',
    name: 'Zen 6 · 9B (No PLE)',
    family: 'Zen 6 Series',
    architecture: 'Dense 9B · Canonical BF16 vs True Ternary PTQ1_0',
    layers: 36,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Aligned Master',
        seed: [-0.18, 0.012],
        juliaMix: 0.92,
        cgaGrades: [0.91, 0.86, 0.76, 0.62, 0.54, 0.4],
        degeneracy: 0.09,
        flowAngle: 0.02,
        status: 'ok',
        note: '8/8 BF16 gate pass · smooth on-shell Cl(4,1) manifold',
      },
      'ptq1-zeroshot': {
        label: 'PTQ1_0 Zero-Shot Collapse (No QAT)',
        seed: [-0.365, 0.195],
        juliaMix: 0.85,
        cgaGrades: [0.28, 0.25, 0.94, 0.9, 0.95, 0.93],
        degeneracy: 0.91,
        flowAngle: 0.74,
        status: 'warn',
        note: 'COLLAPSE (8/8 BF16 -> 1/7): Unrecovered ternary zero-divisor logit drift — toggle 09: ON to see pullback',
      },
      'ptq1-qat': {
        label: 'PTQ1_0 QAT Recovered (1.75 bpw GGUF)',
        seed: [-0.188, 0.021],
        juliaMix: 0.91,
        cgaGrades: [0.88, 0.84, 0.75, 0.6, 0.52, 0.38],
        degeneracy: 0.16,
        flowAngle: 0.06,
        status: 'ok',
        note: 'BF16-teacher STE/KL QAT recovery · restores on-shell geometry · clears hanzo-gate',
      },
    },
  },
  {
    id: 'zenlm/zen6-0.8b',
    name: 'Zen 6 · 0.8B Nano',
    family: 'Zen 6 Series',
    architecture: 'Edge Dense 0.8B · 24 Layers',
    layers: 24,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Master',
        seed: [-0.155, 0.032],
        juliaMix: 0.9,
        cgaGrades: [0.86, 0.8, 0.7, 0.56, 0.48, 0.34],
        degeneracy: 0.12,
        flowAngle: 0.1,
        status: 'ok',
        note: 'Compact dense manifold · high edge spectral density',
      },
      'ptq1-zeroshot': {
        label: 'PTQ1_0 Zero-Shot Collapse',
        seed: [-0.38, -0.21],
        juliaMix: 0.84,
        cgaGrades: [0.24, 0.22, 0.95, 0.91, 0.96, 0.94],
        degeneracy: 0.93,
        flowAngle: -0.68,
        status: 'warn',
        note: 'Severe small-model ternary zero-divisor fracture without QAT',
      },
      'ptq1-qat': {
        label: 'PTQ1_0 QAT Recovered (1.75 bpw)',
        seed: [-0.164, 0.038],
        juliaMix: 0.9,
        cgaGrades: [0.83, 0.77, 0.69, 0.55, 0.46, 0.33],
        degeneracy: 0.19,
        flowAngle: 0.12,
        status: 'ok',
        note: 'True Ternary PTQ1_0 GGUF after BF16-teacher QAT recovery',
      },
    },
  },
  {
    id: 'zenlm/zen6-27b',
    name: 'Zen 6 · 27B Dense',
    family: 'Zen 6 Series',
    architecture: 'Flagship Dense 27B · 48 Layers',
    layers: 48,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Aligned Master',
        seed: [-0.195, -0.015],
        juliaMix: 0.93,
        cgaGrades: [0.95, 0.9, 0.82, 0.68, 0.58, 0.46],
        degeneracy: 0.06,
        flowAngle: -0.05,
        status: 'ok',
        note: 'Deep dense 27B manifold · ultra-low null-cone degeneracy',
      },
      nvfp4: {
        label: 'NVFP4 Blackwell',
        seed: [-0.201, -0.019],
        juliaMix: 0.92,
        cgaGrades: [0.92, 0.87, 0.79, 0.65, 0.55, 0.42],
        degeneracy: 0.11,
        flowAngle: -0.02,
        status: 'ok',
        note: 'Fresh NVFP4 quantize-down from aligned BF16 master',
      },
    },
  },
  {
    id: 'zenlm/zen8-satori',
    name: 'Zen 8 · Satori Collective',
    family: 'Zen 8 Research',
    architecture: 'HIP-0311 · Immutable BF16 Backbone + NVMe .plebank + 1-bit BitDelta',
    layers: 48,
    hasPle: true,
    pleLayer: 2,
    moeRange: [16, 47],
    skuDenseRange: [28, 39],
    regimes: {
      'adaptive-zen8': {
        label: 'adaptive_zen8 (HMEM+PLE+TTT ON · .plebank + BitDelta)',
        seed: [-0.174, 0.008],
        juliaMix: 0.94,
        cgaGrades: [0.98, 0.95, 0.88, 0.78, 0.66, 0.58],
        degeneracy: 0.04,
        flowAngle: 0.0,
        status: 'ok',
        note: '0.0 GiB VRAM NVMe-mmap ML-DSA-65 .plebank + 1-bit BitDelta · maximal witness coherence',
      },
      'weight-only': {
        label: 'weight_only (HMEM=OFF, PLE=OFF, TTT=OFF)',
        seed: [-0.238, 0.068],
        juliaMix: 0.9,
        cgaGrades: [0.76, 0.72, 0.64, 0.52, 0.48, 0.36],
        degeneracy: 0.34,
        flowAngle: 0.25,
        status: 'ok',
        note: 'HIP-0311 strictly separated weight_only control track',
      },
    },
  },
  {
    id: 'zenlm/zen5-120b-a12b',
    name: 'Zen 5 · 120B-A12B MoE',
    family: 'Zen 1–5 Lineage',
    architecture: 'Sparse MoE · 48 Layers',
    layers: 48,
    hasPle: false,
    pleLayer: -1,
    moeRange: [8, 47],
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Sparse MoE',
        seed: [-0.21, 0.036],
        juliaMix: 0.92,
        cgaGrades: [0.9, 0.86, 0.8, 0.66, 0.55, 0.44],
        degeneracy: 0.13,
        flowAngle: 0.14,
        status: 'ok',
        note: 'First-generation Zen sparse MoE routing manifold',
      },
    },
  },
  {
    id: 'zenlm/zen4-70b',
    name: 'Zen 4 · 70B Dense',
    family: 'Zen 1–5 Lineage',
    architecture: 'Frontier Dense 70B · 80 Layers',
    layers: 80,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Master',
        seed: [-0.198, -0.028],
        juliaMix: 0.92,
        cgaGrades: [0.93, 0.88, 0.77, 0.63, 0.5, 0.38],
        degeneracy: 0.1,
        flowAngle: -0.11,
        status: 'ok',
        note: 'Deep 80-layer dense spectral stack',
      },
    },
  },
  {
    id: 'zenlm/zen3-32b',
    name: 'Zen 3 · 32B Reasoning',
    family: 'Zen 1–5 Lineage',
    architecture: 'Dense 32B · 64 Layers',
    layers: 64,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Master',
        seed: [-0.176, 0.056],
        juliaMix: 0.91,
        cgaGrades: [0.89, 0.84, 0.74, 0.6, 0.49, 0.36],
        degeneracy: 0.12,
        flowAngle: 0.21,
        status: 'ok',
        note: 'Reasoning-tuned dense geometry',
      },
    },
  },
  {
    id: 'zenlm/zen2-14b',
    name: 'Zen 2 · 14B Dense',
    family: 'Zen 1–5 Lineage',
    architecture: 'Extended Context 14B · 40 Layers',
    layers: 40,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Master',
        seed: [-0.224, 0.015],
        juliaMix: 0.9,
        cgaGrades: [0.84, 0.78, 0.7, 0.55, 0.45, 0.34],
        degeneracy: 0.16,
        flowAngle: 0.08,
        status: 'ok',
        note: 'Long-context rotary phase geometry',
      },
    },
  },
  {
    id: 'zenlm/zen1-7b',
    name: 'Zen 1 · 7B Foundation',
    family: 'Zen 1–5 Lineage',
    architecture: 'Classic Dense 7B · 32 Layers',
    layers: 32,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Master',
        seed: [-0.242, -0.022],
        juliaMix: 0.89,
        cgaGrades: [0.8, 0.74, 0.66, 0.51, 0.42, 0.3],
        degeneracy: 0.2,
        flowAngle: -0.08,
        status: 'ok',
        note: 'First-generation Zen dense foundation manifold',
      },
    },
  },
  {
    id: 'hanzoai/kai-1',
    name: 'Kai 1 · Typed Decision',
    family: 'Kai & Enso',
    architecture: 'Bidirectional Decision Encoder · 28 Layers',
    layers: 28,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Decision Program',
        seed: [-0.148, 0.062],
        juliaMix: 0.94,
        cgaGrades: [0.96, 0.82, 0.88, 0.72, 0.42, 0.54],
        degeneracy: 0.06,
        flowAngle: 0.31,
        status: 'ok',
        note: 'Calibrated yes/no/choice evidence hyperplane geometry',
      },
    },
  },
  {
    id: 'hanzoai/kai-2',
    name: 'Kai 2 · Probabilistic',
    family: 'Kai & Enso',
    architecture: 'Deep Probabilistic Decision · 36 Layers',
    layers: 36,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Calibrated',
        seed: [-0.156, -0.058],
        juliaMix: 0.94,
        cgaGrades: [0.97, 0.88, 0.9, 0.78, 0.46, 0.6],
        degeneracy: 0.05,
        flowAngle: -0.28,
        status: 'ok',
        note: 'Tightly folded decision cone with calibrated residual fiber',
      },
    },
  },
  {
    id: 'hanzoai/enso-1',
    name: 'Enso 1 · Geometric Flow',
    family: 'Kai & Enso',
    architecture: 'Continuous Representation Backbone · 32 Layers',
    layers: 32,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Continuous',
        seed: [-0.205, 0.088],
        juliaMix: 0.91,
        cgaGrades: [0.88, 0.94, 0.84, 0.76, 0.6, 0.52],
        degeneracy: 0.09,
        flowAngle: 0.42,
        status: 'ok',
        note: 'Rotational equivariant Cl(4,1) conformal flow',
      },
    },
  },
  {
    id: 'hanzoai/enso-2',
    name: 'Enso 2 · Clifford Equivariant',
    family: 'Kai & Enso',
    architecture: 'Multivector Geometric Backbone · 40 Layers',
    layers: 40,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Equivariant',
        seed: [-0.188, -0.082],
        juliaMix: 0.93,
        cgaGrades: [0.94, 0.96, 0.92, 0.84, 0.68, 0.62],
        degeneracy: 0.06,
        flowAngle: -0.36,
        status: 'ok',
        note: 'Full 6-grade Cl(4,1) blade energy balance',
      },
    },
  },
  {
    id: 'hanzoai/sekai-1',
    name: 'Sekai 1 · World Model',
    family: 'Sekai & Jin',
    architecture: 'Interactive World Dynamics · 44 Layers',
    layers: 44,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 World Sim',
        seed: [-0.232, 0.072],
        juliaMix: 0.91,
        cgaGrades: [0.86, 0.92, 0.9, 0.82, 0.7, 0.56],
        degeneracy: 0.11,
        flowAngle: 0.52,
        status: 'ok',
        note: 'Spatiotemporal conformal world-state manifold',
      },
    },
  },
  {
    id: 'hanzoai/jin-1',
    name: 'Jin 1 · Multimodal Fusion',
    family: 'Sekai & Jin',
    architecture: 'Cross-Attention Multimodal · 36 Layers',
    layers: 36,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Dual-Stream',
        seed: [-0.168, -0.038],
        juliaMix: 0.92,
        cgaGrades: [0.9, 0.91, 0.85, 0.72, 0.58, 0.48],
        degeneracy: 0.09,
        flowAngle: -0.18,
        status: 'ok',
        note: 'Verified modality-tagged fusion (ML/JinPipeline.lean)',
      },
    },
  },
  {
    id: 'hanzoai/jin-2',
    name: 'Jin 2 · Unified Omni',
    family: 'Sekai & Jin',
    architecture: 'Unified Any-to-Any Backbone · 48 Layers',
    layers: 48,
    hasPle: false,
    pleLayer: -1,
    moeRange: [12, 47],
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Omni-Modal',
        seed: [-0.182, 0.044],
        juliaMix: 0.93,
        cgaGrades: [0.94, 0.95, 0.89, 0.79, 0.64, 0.55],
        degeneracy: 0.07,
        flowAngle: 0.24,
        status: 'ok',
        note: 'Unified text/vision/audio/action Cl(4,1) fusion',
      },
    },
  },
  {
    id: 'hanzoai/koma',
    name: 'Koma · Creative Video',
    family: 'Creative Suite',
    architecture: 'Temporal Diffusion Transformer · 36 Layers',
    layers: 36,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Spatiotemporal',
        seed: [-0.212, 0.094],
        juliaMix: 0.9,
        cgaGrades: [0.85, 0.92, 0.88, 0.8, 0.66, 0.58],
        degeneracy: 0.12,
        flowAngle: 0.48,
        status: 'ok',
        note: 'Temporal motion-field hypergeometry',
      },
    },
  },
  {
    id: 'hanzoai/iro',
    name: 'Iro · Creative Image',
    family: 'Creative Suite',
    architecture: 'Flow-Matching DiT · 32 Layers',
    layers: 32,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Flow-Match',
        seed: [-0.174, -0.068],
        juliaMix: 0.92,
        cgaGrades: [0.92, 0.9, 0.94, 0.76, 0.54, 0.62],
        degeneracy: 0.08,
        flowAngle: -0.32,
        status: 'ok',
        note: 'High-chroma spectral dispersion flow manifold',
      },
    },
  },
  {
    id: 'hanzoai/koe',
    name: 'Koe · Creative Speech',
    family: 'Creative Suite',
    architecture: 'Acoustic Prosody Codec · 24 Layers',
    layers: 24,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Voice Codec',
        seed: [-0.158, 0.026],
        juliaMix: 0.91,
        cgaGrades: [0.88, 0.94, 0.76, 0.64, 0.48, 0.4],
        degeneracy: 0.1,
        flowAngle: 0.15,
        status: 'ok',
        note: 'Harmonic formant vertical striation profile',
      },
    },
  },
  {
    id: 'hanzoai/uta',
    name: 'Uta · Creative Music',
    family: 'Creative Suite',
    architecture: 'Polyphonic Spectral DiT · 32 Layers',
    layers: 32,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Polyphonic',
        seed: [-0.194, 0.064],
        juliaMix: 0.92,
        cgaGrades: [0.91, 0.89, 0.91, 0.82, 0.58, 0.64],
        degeneracy: 0.09,
        flowAngle: 0.38,
        status: 'ok',
        note: 'Harmonic overtone Joyal species resonance',
      },
    },
  },
  {
    id: 'hanzoai/oto',
    name: 'Oto · Creative Foley',
    family: 'Creative Suite',
    architecture: 'Transient Acoustic Synthesis · 24 Layers',
    layers: 24,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 Transient Audio',
        seed: [-0.228, -0.052],
        juliaMix: 0.89,
        cgaGrades: [0.84, 0.88, 0.82, 0.74, 0.62, 0.49],
        degeneracy: 0.14,
        flowAngle: -0.26,
        status: 'ok',
        note: 'Broadband transient fracture plane geometry',
      },
    },
  },
  {
    id: 'hanzoai/mori',
    name: 'Mori · Creative 3D',
    family: 'Creative Suite',
    architecture: 'Spatial Gaussian & Mesh Latent · 36 Layers',
    layers: 36,
    hasPle: false,
    pleLayer: -1,
    moeRange: null,
    skuDenseRange: null,
    regimes: {
      bf16: {
        label: 'BF16 3D Conformal',
        seed: [-0.184, -0.012],
        juliaMix: 0.93,
        cgaGrades: [0.93, 0.96, 0.9, 0.86, 0.72, 0.6],
        degeneracy: 0.07,
        flowAngle: -0.08,
        status: 'ok',
        note: '3D conformal geometric algebra blade symmetry',
      },
    },
  },
]

export const COMPARE_PRESETS: ComparePreset[] = [
  {
    id: 'zen7-ple',
    label: 'Zen 7: PLE ON vs PLE OFF Collapse',
    split: [
      { modelId: 'zenlm/zen7-35b-a3b', regimeId: 'bf16-ple-on', layer: 2 },
      { modelId: 'zenlm/zen7-35b-a3b', regimeId: 'ple-off-collapse', layer: 2 },
    ],
    grid2: [
      { modelId: 'zenlm/zen7-35b-a3b', regimeId: 'bf16-ple-on', layer: 2 },
      { modelId: 'zenlm/zen7-35b-a3b', regimeId: 'ple-off-collapse', layer: 2 },
      { modelId: 'zenlm/zen7-35b-a3b-coder', regimeId: 'bf16-ple-on', layer: 28 },
      { modelId: 'zenlm/zen7-35b-a3b', regimeId: 'mini-ptq1-host-ple', layer: 20 },
    ],
  },
  {
    id: 'zen6-qat',
    label: 'Zen 6 9B: BF16 vs PTQ1_0 Zero-Shot vs QAT',
    split: [
      { modelId: 'zenlm/zen6-9b', regimeId: 'ptq1-zeroshot', layer: 18 },
      { modelId: 'zenlm/zen6-9b', regimeId: 'ptq1-qat', layer: 18 },
    ],
    grid2: [
      { modelId: 'zenlm/zen6-9b', regimeId: 'bf16', layer: 18 },
      { modelId: 'zenlm/zen6-9b', regimeId: 'ptq1-zeroshot', layer: 18 },
      { modelId: 'zenlm/zen6-9b', regimeId: 'ptq1-qat', layer: 18 },
      { modelId: 'zenlm/zen6-27b', regimeId: 'nvfp4', layer: 24 },
    ],
  },
  {
    id: 'zen8-hip0311',
    label: 'Zen 8 HIP-0311: weight_only vs adaptive_zen8',
    split: [
      { modelId: 'zenlm/zen8-satori', regimeId: 'weight-only', layer: 24 },
      { modelId: 'zenlm/zen8-satori', regimeId: 'adaptive-zen8', layer: 24 },
    ],
    grid2: [
      { modelId: 'zenlm/zen8-satori', regimeId: 'weight-only', layer: 2 },
      { modelId: 'zenlm/zen8-satori', regimeId: 'adaptive-zen8', layer: 2 },
      { modelId: 'zenlm/zen7-35b-a3b', regimeId: 'bf16-ple-on', layer: 2 },
      { modelId: 'zenlm/zen7-35b-a3b', regimeId: 'ple-off-collapse', layer: 2 },
    ],
  },
  {
    id: 'ecosystem',
    label: 'Ecosystem: Zen 7 · Kai 2 · Enso 2 · Jin 2',
    split: [
      { modelId: 'zenlm/zen7-35b-a3b', regimeId: 'bf16-ple-on', layer: 2 },
      { modelId: 'zenlm/zen8-satori', regimeId: 'adaptive-zen8', layer: 2 },
    ],
    grid2: [
      { modelId: 'zenlm/zen7-35b-a3b', regimeId: 'bf16-ple-on', layer: 2 },
      { modelId: 'hanzoai/kai-2', regimeId: 'bf16', layer: 18 },
      { modelId: 'hanzoai/enso-2', regimeId: 'bf16', layer: 20 },
      { modelId: 'hanzoai/jin-2', regimeId: 'bf16', layer: 24 },
    ],
  },
]

export const GRID3_CELLS: CompareCellSpec[] = [
  { modelId: 'zenlm/zen6-9b', regimeId: 'bf16', layer: 18 },
  { modelId: 'zenlm/zen6-9b', regimeId: 'ptq1-zeroshot', layer: 18 },
  { modelId: 'zenlm/zen6-9b', regimeId: 'ptq1-qat', layer: 18 },
  { modelId: 'zenlm/zen7-35b-a3b', regimeId: 'bf16-ple-on', layer: 2 },
  { modelId: 'zenlm/zen7-35b-a3b', regimeId: 'ple-off-collapse', layer: 2 },
  { modelId: 'zenlm/zen8-satori', regimeId: 'adaptive-zen8', layer: 24 },
  { modelId: 'hanzoai/kai-2', regimeId: 'bf16', layer: 18 },
  { modelId: 'hanzoai/enso-2', regimeId: 'bf16', layer: 20 },
  { modelId: 'hanzoai/iro', regimeId: 'bf16', layer: 16 },
]

export function findModelById(id: string): ModelCatalogEntry {
  return MODEL_CATALOG.find((m) => m.id === id) ?? MODEL_CATALOG[0]
}

export function resolveLayerDescriptor(
  model: ModelCatalogEntry,
  regimeId: string,
  layerIdx: number,
  customOverride: ResolvedLayerDescriptor | null = null
): ResolvedLayerDescriptor {
  if (customOverride) return customOverride

  const regime = model.regimes[regimeId] ?? Object.values(model.regimes)[0]
  const total = Math.max(1, model.layers - 1)
  const clampedLayer = Math.max(0, Math.min(model.layers - 1, layerIdx))
  const t = clampedLayer / total
  const wave = Math.sin(clampedLayer * 0.41) * 0.014
  const wave2 = Math.cos(clampedLayer * 0.29) * 0.012

  let role = `L${clampedLayer} · Residual Transformer Block`
  let pleBoost = 0.0
  let degenMod = 0.0

  if (model.hasPle && clampedLayer === model.pleLayer) {
    role =
      regimeId === 'ple-off-collapse'
        ? `L${clampedLayer} · PLE STRIPPED (Zero-Shot Collapse Point)`
        : `L${clampedLayer} · PLE Anchor (ple_layer_ids=[${model.pleLayer}])`
    pleBoost = regimeId === 'ple-off-collapse' ? -0.25 : 0.14
    degenMod = regimeId === 'ple-off-collapse' ? 0.08 : -0.03
  } else if (
    model.skuDenseRange &&
    clampedLayer >= model.skuDenseRange[0] &&
    clampedLayer <= model.skuDenseRange[1]
  ) {
    role = `L${clampedLayer} · Shared MoE + SKU Dense Projections (57 modules)`
    pleBoost = 0.09
  } else if (
    model.moeRange &&
    clampedLayer >= model.moeRange[0] &&
    clampedLayer <= model.moeRange[1]
  ) {
    role = `L${clampedLayer} · Shared Routed MoE Experts (91% params)`
    pleBoost = 0.05
  } else if (model.hasPle && regimeId === 'ple-off-collapse' && clampedLayer > model.pleLayer) {
    role = `L${clampedLayer} · Downstream PLE-Starved Drift`
    degenMod = 0.06 * t
  }

  const grades = regime.cgaGrades.map((g, i) => {
    const mod =
      Math.sin((clampedLayer + 1) * (0.23 + i * 0.07)) * 0.08 + pleBoost * (i < 3 ? 0.5 : -0.2)
    return Math.max(0.08, Math.min(1.0, g + mod))
  }) as CgaGradeTuple

  return {
    schema: SATORI_FINGERPRINT_SCHEMA,
    source: 'calibrated_architectural_telemetry',
    modelId: model.id,
    modelName: model.name,
    regimeId,
    regimeLabel: regime.label,
    layer: clampedLayer,
    totalLayers: model.layers,
    layerRole: role,
    seed: [
      regime.seed[0] + wave + (t - 0.5) * 0.025,
      regime.seed[1] + wave2 + pleBoost * 0.08,
    ],
    juliaMix: regime.juliaMix,
    cgaGrades: grades,
    degeneracy: Math.max(0.02, Math.min(0.98, regime.degeneracy + degenMod)),
    flowAngle: regime.flowAngle + (t - 0.5) * 0.16,
    status: regime.status,
    note: regime.note,
  }
}

export function parseImportedFingerprint(rawJson: string): ResolvedLayerDescriptor {
  const parsed = JSON.parse(rawJson) as Record<string, unknown>
  if (parsed.schema !== SATORI_FINGERPRINT_SCHEMA) {
    throw new Error(
      `Expected schema "${SATORI_FINGERPRINT_SCHEMA}", received "${String(parsed.schema ?? 'missing')}"`
    )
  }
  const seed = parsed.seed
  const grades = parsed.cgaGrades
  if (!Array.isArray(seed) || seed.length !== 2 || !Array.isArray(grades) || grades.length !== 6) {
    throw new Error('Fingerprint JSON must include numeric seed[2] and cgaGrades[6].')
  }
  const degeneracy = Number(parsed.degeneracy ?? 0.1)
  return {
    schema: SATORI_FINGERPRINT_SCHEMA,
    source: 'gen_satori_fingerprint_live',
    modelId: String(parsed.modelId ?? 'custom/model'),
    modelName: String(parsed.modelName ?? parsed.modelId ?? 'Imported Model'),
    regimeId: String(parsed.regimeId ?? 'imported'),
    regimeLabel: String(parsed.regimeLabel ?? 'Live Safetensors / GGUF Fingerprint'),
    layer: Number(parsed.layer ?? 0),
    totalLayers: Number(parsed.totalLayers ?? 40),
    layerRole: String(parsed.layerRole ?? 'Live Imported Tensor Layer'),
    seed: [Number(seed[0]), Number(seed[1])],
    juliaMix: Number(parsed.juliaMix ?? 0.92),
    cgaGrades: grades.map(Number) as CgaGradeTuple,
    degeneracy: Math.max(0, Math.min(0.98, degeneracy)),
    flowAngle: Number(parsed.flowAngle ?? 0.0),
    status: degeneracy > 0.5 ? 'warn' : 'ok',
    note: String(parsed.note ?? 'Loaded via gen satori fingerprint JSON'),
  }
}
