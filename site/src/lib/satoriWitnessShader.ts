/**
 * Satori Cayley-Dickson & Conformal Geometric Algebra Cl(4,1) WebGL2 Shader Engine.
 *
 * Implements 60fps GPU rendering of:
 *   - On-shell Cayley-Dickson / Cl(4,1) connected symmetric Julia hypergeometry
 *     with feathery vertical crystalline striations and central Witt null-cone diamond void.
 *   - Pitch-black degenerate exterior & zero-divisor collapse regions when Witnesses are OFF.
 *   - 9 numbered shader/witness modules (01:..09:), featuring Module 09: Off-Shell Witness
 *     Pullback illuminating the black void with emerald/lime cathedral flame peaks and
 *     sweeping magenta/cyan/yellow/orange curved hyperbolic pullback ribbons.
 *   - Interactive conformal vortex warp + scissor-based Single, Split A/B Wipe, and
 *     2x2 / 3x3 Uniform Cross-Model Matrix rendering on a single WebGL2 context.
 *   - Automatic Canvas 2D fallback when WebGL2 is unavailable.
 */

export interface SatoriModuleConfig {
  id: number
  code: string
  name: string
  led: 'cyan' | 'pink' | 'white' | 'emerald'
  enabled: boolean
  weight: number
}

export interface SatoriShaderParams {
  masterChroma: number
  epsilonChroma: number
  juliaMix: number
  baseFlowAngle: number
  seedX: number
  seedY: number
  zoom: number
  renderScale: number
  witnessGain: number
  ribbonGain: number
  striationFreq: number
  vortexStrength: number
  degeneracyBias: number
  hornSharpness: number
  panX: number
  panY: number
}

export interface SatoriSliderDef {
  key: keyof SatoriShaderParams
  label: string
  min: number
  max: number
  step: number
  defaultValue: number
  emerald?: boolean
}

export type SatoriVisualPreset = 1 | 2 | 3 | 4

export const DEFAULT_SATORI_MODULES: SatoriModuleConfig[] = [
  { id: 0, code: '01:', name: 'Spectral Fold', led: 'cyan', enabled: true, weight: 0.88 },
  { id: 1, code: '02:', name: 'Cl(4,1) Grades', led: 'cyan', enabled: true, weight: 0.82 },
  { id: 2, code: '03:', name: 'Hypergeometry', led: 'pink', enabled: true, weight: 0.92 },
  { id: 3, code: '04:', name: 'Cayley-Dickson', led: 'cyan', enabled: true, weight: 0.78 },
  { id: 4, code: '05:', name: 'Witt Null Cone', led: 'white', enabled: true, weight: 0.74 },
  { id: 5, code: '06:', name: 'Horn Boundary', led: 'cyan', enabled: true, weight: 0.76 },
  { id: 6, code: '07:', name: 'Fiber Residual', led: 'pink', enabled: true, weight: 0.72 },
  { id: 7, code: '08:', name: 'Joyal Species', led: 'white', enabled: true, weight: 0.64 },
  { id: 8, code: '09:', name: 'Witness Pullback', led: 'emerald', enabled: true, weight: 1.02 },
]

export const SATORI_SLIDER_DEFS: SatoriSliderDef[] = [
  // Row 1
  { key: 'masterChroma', label: 'Master Chroma', min: 0.0, max: 1.5, step: 0.01, defaultValue: 1.06 },
  { key: 'epsilonChroma', label: 'Epsilon Chroma', min: 0.0, max: 1.5, step: 0.01, defaultValue: 0.78 },
  { key: 'juliaMix', label: 'Julia Mix', min: 0.0, max: 1.0, step: 0.01, defaultValue: 0.92 },
  { key: 'baseFlowAngle', label: 'Base-Flow Angle', min: -3.14, max: 3.14, step: 0.01, defaultValue: 0.0 },
  // Row 2
  { key: 'seedX', label: 'Julia Seed x0', min: -0.65, max: 0.35, step: 0.002, defaultValue: -0.185 },
  { key: 'seedY', label: 'Julia Seed y0', min: -0.45, max: 0.45, step: 0.002, defaultValue: 0.018 },
  { key: 'zoom', label: 'Camera Zoom', min: 0.45, max: 3.2, step: 0.01, defaultValue: 1.04 },
  { key: 'renderScale', label: 'Render Scale', min: 0.5, max: 2.0, step: 0.05, defaultValue: 1.0 },
  // Row 3
  { key: 'witnessGain', label: 'Witness Pullback', min: 0.0, max: 1.6, step: 0.01, defaultValue: 1.18, emerald: true },
  { key: 'ribbonGain', label: 'Pullback Ribbons', min: 0.0, max: 1.6, step: 0.01, defaultValue: 0.0 },
  { key: 'striationFreq', label: 'Spectral Striation', min: 0.3, max: 2.0, step: 0.01, defaultValue: 1.12 },
  { key: 'vortexStrength', label: 'Vortex Warp', min: -2.2, max: 2.2, step: 0.01, defaultValue: 0.0 },
  // Row 4
  { key: 'degeneracyBias', label: 'Zero-Divisor Bias', min: -0.4, max: 0.7, step: 0.01, defaultValue: 0.0 },
  { key: 'hornSharpness', label: 'Horn Sharpness', min: 0.3, max: 2.0, step: 0.01, defaultValue: 1.12 },
  { key: 'panX', label: 'Pan X', min: -1.2, max: 1.2, step: 0.005, defaultValue: 0.0 },
  { key: 'panY', label: 'Pan Y', min: -1.0, max: 1.0, step: 0.005, defaultValue: 0.0 },
]

export const DEFAULT_SATORI_PARAMS: SatoriShaderParams = SATORI_SLIDER_DEFS.reduce(
  (acc, item) => {
    acc[item.key] = item.defaultValue
    return acc
  },
  {} as SatoriShaderParams
)

export function getPresetPatch(preset: SatoriVisualPreset): {
  params: Partial<SatoriShaderParams>
  moduleOverrides: Record<number, Partial<Pick<SatoriModuleConfig, 'enabled' | 'weight'>>>
  vortexCenter: [number, number]
} {
  if (preset === 1) {
    return {
      params: {
        masterChroma: 0.04,
        epsilonChroma: 0.35,
        witnessGain: 0.0,
        ribbonGain: 0.0,
        vortexStrength: 0.0,
        striationFreq: 1.15,
        zoom: 1.08,
        panX: 0.0,
        panY: 0.0,
      },
      moduleOverrides: {
        2: { enabled: false },
        8: { enabled: false },
      },
      vortexCenter: [0.0, 0.0],
    }
  }
  if (preset === 2) {
    return {
      params: {
        masterChroma: 1.08,
        epsilonChroma: 0.78,
        witnessGain: 0.0,
        ribbonGain: 0.0,
        vortexStrength: 0.0,
        striationFreq: 1.15,
        zoom: 1.08,
        panX: 0.0,
        panY: 0.0,
      },
      moduleOverrides: {
        2: { enabled: true },
        8: { enabled: false },
      },
      vortexCenter: [0.0, 0.0],
    }
  }
  if (preset === 3) {
    return {
      params: {
        masterChroma: 1.06,
        epsilonChroma: 0.78,
        witnessGain: 1.18,
        ribbonGain: 0.0,
        vortexStrength: 0.0,
        striationFreq: 1.12,
        zoom: 1.04,
        panX: 0.0,
        panY: 0.0,
      },
      moduleOverrides: {
        2: { enabled: true },
        8: { enabled: true, weight: 1.02 },
      },
      vortexCenter: [0.0, 0.0],
    }
  }
  return {
    params: {
      masterChroma: 1.14,
      epsilonChroma: 0.92,
      witnessGain: 1.08,
      ribbonGain: 1.18,
      vortexStrength: 1.38,
      striationFreq: 1.08,
      zoom: 0.98,
      panX: 0.0,
      panY: 0.0,
    },
    moduleOverrides: {
      2: { enabled: true },
      8: { enabled: true, weight: 1.05 },
    },
    vortexCenter: [0.04, -0.02],
  }
}

export const SATORI_VERT_SRC = `#version 300 es
precision highp float;
out vec2 v_uv;
void main() {
  vec2 pos = vec2((gl_VertexID << 1) & 2, gl_VertexID & 2);
  v_uv = pos;
  gl_Position = vec4(pos * 2.0 - 1.0, 0.0, 1.0);
}`

export const SATORI_FRAG_SRC = `#version 300 es
precision highp float;

in vec2 v_uv;
out vec4 outColor;

uniform vec2  u_resolution;
uniform vec4  u_tile;
uniform float u_time;

uniform vec2  u_seed;
uniform float u_julia_mix;
uniform float u_base_flow_angle;
uniform float u_master_chroma;
uniform float u_epsilon_chroma;
uniform float u_zoom;
uniform vec2  u_pan;
uniform float u_render_scale;

uniform float u_cga_grades[6];
uniform float u_degeneracy;

uniform float u_witness_gain;
uniform float u_ribbon_gain;
uniform float u_striation_freq;
uniform float u_vortex_strength;
uniform vec2  u_vortex_center;
uniform float u_horn_sharpness;

uniform float u_mod_enable[9];
uniform float u_mod_weight[9];

const float PI = 3.14159265359;
const float TAU = 6.28318530718;

vec2 cmul(vec2 a, vec2 b) {
  return vec2(a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x);
}
mat2 rot2(float a) {
  float c = cos(a), s = sin(a);
  return mat2(c, -s, s, c);
}

vec3 opalescentPalette(float t) {
  vec3 cCyan    = vec3(0.02, 0.94, 1.00);
  vec3 cMagenta = vec3(1.00, 0.16, 0.76);
  vec3 cCoral   = vec3(1.00, 0.46, 0.16);
  vec3 cYellow  = vec3(1.00, 0.94, 0.22);
  vec3 cMint    = vec3(0.18, 1.00, 0.72);
  float f = fract(t) * 5.0;
  vec3 col = mix(cCyan, cMagenta, smoothstep(0.0, 1.0, f));
  col = mix(col, cCoral,   smoothstep(1.0, 2.0, f));
  col = mix(col, cYellow,  smoothstep(2.0, 3.0, f));
  col = mix(col, cMint,    smoothstep(3.0, 4.0, f));
  col = mix(col, cCyan,    smoothstep(4.0, 5.0, f));
  return col;
}

float triWave(float x) {
  return 1.0 - abs(fract(x) * 2.0 - 1.0);
}

void main() {
  vec2 localPx = gl_FragCoord.xy - u_tile.xy;
  vec2 uv = localPx / max(u_tile.zw, vec2(1.0));
  float aspect = u_tile.z / max(u_tile.w, 1.0);

  vec2 p0 = (uv - 0.5) * vec2(aspect, 1.0) * (2.55 / max(u_zoom, 0.25)) + u_pan;

  vec2 p = p0;
  float vortexSwirlAmt = 0.0;
  float vortexRingPhase = 0.0;
  if (abs(u_vortex_strength) > 0.001) {
    vec2 dv = p - u_vortex_center;
    float r = length(dv);
    float ang = atan(dv.y, dv.x);
    float radialFalloff = exp(-r * 0.38);
    float swirl = u_vortex_strength * (2.15 / (0.26 + r)) * (0.42 + 0.58 * radialFalloff);
    float ripple = 1.0 + 0.11 * sin(r * 10.5 - ang * 2.0 - u_time * 0.9) * clamp(abs(u_vortex_strength), 0.0, 1.5);
    float newAng = ang + swirl;
    p = u_vortex_center + vec2(cos(newAng), sin(newAng)) * (r * ripple);
    vortexSwirlAmt = clamp(abs(u_vortex_strength) * (0.35 + 0.65 * radialFalloff), 0.0, 1.8);
    vortexRingPhase = log(r + 0.065) * 4.6 - newAng * 1.4;
  }

  float mFold    = u_mod_enable[0] * u_mod_weight[0];
  float mCga     = u_mod_enable[1] * u_mod_weight[1];
  float mChroma  = u_mod_enable[2] * u_mod_weight[2];
  float mCD      = u_mod_enable[3] * u_mod_weight[3];
  float mWitt    = u_mod_enable[4] * u_mod_weight[4];
  float mHorn    = u_mod_enable[5] * u_mod_weight[5];
  float mFiber   = u_mod_enable[6] * u_mod_weight[6];
  float mJoyal   = u_mod_enable[7] * u_mod_weight[7];
  float mWitness = u_mod_enable[8] * u_mod_weight[8];

  vec2 pr = rot2(u_base_flow_angle * 0.55) * p;

  float g0 = u_cga_grades[0];
  float g1 = u_cga_grades[1];
  float g2 = u_cga_grades[2];
  float g3 = u_cga_grades[3];
  float g4 = u_cga_grades[4];
  float g5 = u_cga_grades[5];

  vec2 seedMapped = vec2(-0.56 + u_seed.x * 1.18, u_seed.y * 0.92);
  vec2 z = vec2(pr.y * 0.86, pr.x * 1.02);
  vec2 dz = vec2(1.0, 0.0);
  vec2 w = vec2(pr.x * 0.35, pr.y * 0.35);

  vec2 c = mix(z * 0.82, seedMapped, u_julia_mix);

  float escaped = 0.0;
  float escIter = 0.0;
  float minOrbitR = 1e5;
  float minAxisTrap = 1e5;
  float smoothStriation = 0.0;
  float striationNorm = 0.0;
  float wingFold = 0.0;
  float fiberEnergy = 0.0;
  vec2  zEsc = z;
  vec2  wEsc = w;

  float escapeR2 = mix(64.0, 18.0, clamp(u_degeneracy, 0.0, 1.0));
  float degenPerturb = u_degeneracy * u_degeneracy * 0.34;

  const int MAX_ITER = 64;
  for (int i = 0; i < MAX_ITER; i++) {
    float fi = float(i);
    dz = 2.0 * cmul(z, dz) + (1.0 - u_julia_mix) * 0.82;
    vec2 z2 = cmul(z, z);

    vec2 cdShift = vec2(
      0.022 * mCD * (g2 - 0.5) * cos(w.y * 2.4) - degenPerturb * (0.65 + 0.55 * sin(z.y * 3.1)),
      0.018 * mCga * (g1 - 0.5) * sin(w.x * 2.4) + degenPerturb * 0.48 * sin(z.x * 3.7)
    );

    vec2 zNext = z2 + c + cdShift;
    vec2 wNext = vec2(
      0.62 * w.x + 0.24 * sin(zNext.y * 2.4 + g0),
      0.62 * w.y + 0.24 * cos(zNext.x * 2.4 + g3)
    );

    float r2 = dot(zNext, zNext);
    float decay = exp(-fi * 0.14);

    minOrbitR = min(minOrbitR, sqrt(r2));
    minAxisTrap = min(minAxisTrap, min(abs(zNext.x), abs(zNext.y)));
    smoothStriation += (0.5 + 0.5 * sin(zNext.y * 4.2 + wNext.x * 2.0)) * decay;
    striationNorm += decay;
    wingFold += exp(-abs(zNext.y) * 1.8) * decay;
    fiberEnergy += length(wNext - w) * decay;

    z = zNext;
    w = wNext;

    if (r2 > escapeR2) {
      escaped = 1.0;
      float logZn = log(max(r2, 1.0001)) * 0.5;
      float nu = log(max(logZn / log(2.0), 1e-4)) / log(2.0);
      escIter = fi + 1.0 - clamp(nu, -1.0, 2.0);
      zEsc = z;
      wEsc = w;
      break;
    }
  }

  float rFinal = length(z);
  float drFinal = max(length(dz), 1e-4);
  float distEst = escaped > 0.5 ? (0.5 * rFinal * log(max(rFinal, 1.001)) / drFinal) : 0.0;
  float edgeSoft = smoothstep(0.0, 0.0085 / max(u_zoom, 0.4), distEst);

  float astroid = pow(abs(pr.x * 1.18) + 1e-5, 0.58) + pow(abs(pr.y * 0.96) + 1e-5, 0.58);
  float diamondR = (0.34 + 0.16 * mWitt * (0.5 + 0.5 * g4) + 0.28 * u_degeneracy);
  float inDiamondVoid = 1.0 - smoothstep(diamondR - 0.018, diamondR + 0.014, astroid);

  float collapseFissure = 0.0;
  if (u_degeneracy > 0.28) {
    float collapseAmt = smoothstep(0.28, 0.88, u_degeneracy);
    float f1 = abs(sin(pr.x * 11.0 + sin(pr.y * 6.0) * 0.9));
    float f2 = abs(cos(pr.y * 8.5 - abs(pr.x) * 4.5));
    float crack = 1.0 - smoothstep(0.0, 0.38 * collapseAmt, f1 * f2);
    collapseFissure = crack * collapseAmt * 0.95;
  }

  float offShell = clamp(max(max(edgeSoft * escaped, inDiamondVoid), collapseFissure), 0.0, 1.0);

  vec3 onShellCol = vec3(0.0);
  if (offShell < 0.995) {
    float orbitPhase = smoothStriation / max(striationNorm, 1e-4);

    float warpX = pr.x + sin(pr.y * 3.2 + orbitPhase * 4.5) * (0.016 + 0.014 * mCD);
    float slitCoarse = triWave(warpX * (26.0 * u_striation_freq) + orbitPhase * 1.45);
    float slitFine   = triWave(warpX * (68.0 * u_striation_freq) - orbitPhase * 2.2 + w.x * 0.55);
    float slitMicro  = 0.5 + 0.5 * cos(warpX * (155.0 * u_striation_freq) + pr.y * 8.0 + orbitPhase * 6.0);

    float crystalRidge = pow(slitCoarse, 0.72) * (0.48 + 0.52 * pow(slitFine, 1.15)) * (0.76 + 0.24 * slitMicro);
    float fractureSlit = smoothstep(0.08, 0.24, slitFine);
    float slitPattern = mix(0.85, crystalRidge * (0.30 + 0.70 * fractureSlit), clamp(mFold, 0.0, 1.0));

    float lobeVolume = clamp(1.0 - minOrbitR * 0.82, 0.0, 1.0);
    float hornEdge = exp(-minAxisTrap * (5.2 * u_horn_sharpness));
    float outerContour = 1.0 - smoothstep(0.0, 0.14, abs(offShell - 0.15));
    float relief = clamp(0.24 + 0.56 * slitPattern + 0.34 * lobeVolume + 0.24 * mHorn * hornEdge, 0.0, 1.35);

    vec3 deepCharcoal = vec3(0.08, 0.10, 0.14);
    vec3 coolSilver   = vec3(0.68, 0.73, 0.80);
    vec3 pureAlabaster= vec3(0.95, 0.97, 1.00);
    vec3 baseSilver = mix(deepCharcoal, coolSilver, smoothstep(0.10, 0.62, relief));
    baseSilver = mix(baseSilver, pureAlabaster, smoothstep(0.62, 1.12, relief));
    baseSilver += vec3(0.05, 0.08, 0.12) * pow(slitFine, 3.2) * mFold;
    baseSilver *= (0.78 + 0.22 * (1.0 - outerContour * 0.35));

    float radialWing = length(vec2(pr.x * 0.92, pr.y * 0.72));
    float joyalSym = mJoyal * 0.24 * cos(atan(abs(pr.y), abs(pr.x) + 0.05) * 6.0 + wingFold * 1.6);
    float specT = orbitPhase * 2.15
      + slitCoarse * 0.42
      + lobeVolume * 0.68
      + mCga * (g0 * 0.22 + g1 * 0.35 + g2 * 0.42 + g5 * 0.30) * (abs(pr.x) * 0.55 + abs(pr.y) * 0.42)
      + mFiber * fiberEnergy * 0.36
      + joyalSym
      + vortexRingPhase * 0.26 * vortexSwirlAmt
      + u_time * 0.06;

    vec3 strata = opalescentPalette(specT);
    vec3 strataHi = opalescentPalette(specT * 1.48 + 0.27);
    vec3 irid = mix(strata, strataHi, 0.38 * slitFine);
    irid *= (0.28 + 0.96 * slitPattern);
    irid += vec3(0.95, 0.98, 1.0) * pow(hornEdge * slitCoarse, 2.4) * 0.38 * mHorn;

    float wingTipFade = smoothstep(0.66, 1.28, radialWing) * clamp(1.18 - u_epsilon_chroma * 0.58, 0.12, 0.92);
    vec3 chromaCol = mix(irid, baseSilver * 1.06, wingTipFade * 0.78);

    float chromaAmt = clamp(u_master_chroma * mChroma, 0.0, 1.0);
    float chromaBoost = max(u_master_chroma - 1.0, 0.0) * mChroma;
    onShellCol = mix(baseSilver, chromaCol * (1.0 + 0.30 * chromaBoost), chromaAmt);

    float diamondRim = smoothstep(diamondR - 0.006, diamondR + 0.055, astroid);
    onShellCol *= mix(0.06, 1.0, diamondRim);
  }

  vec3 offShellCol = vec3(0.0);

  if (offShell > 0.005 && mWitness * u_witness_gain > 0.001) {
    float escAngle = atan(zEsc.y, zEsc.x);
    float normNu = clamp(escIter / float(MAX_ITER), 0.0, 1.0);
    float rOut = length(pr);

    float fanX = pr.x / (0.42 + abs(pr.y) * 0.46);
    float spireFreq1 = 5.2 + 2.8 * mFold;
    float spireFreq2 = 12.5 + 5.5 * mFold;
    float spireFreq3 = 28.0 * u_striation_freq;

    float waveMod = sin(normNu * 8.0 + escAngle * 1.5 + u_base_flow_angle) * 0.24
                  + wEsc.x * 0.10
                  + vortexRingPhase * 0.22 * vortexSwirlAmt;

    float spire1 = pow(triWave(fanX * spireFreq1 + waveMod), 2.8);
    float spire2 = pow(triWave(pr.x * spireFreq2 - abs(pr.y) * 1.35 + normNu * 3.2 + waveMod), 3.2);
    float feather = pow(triWave(pr.x * spireFreq3 + sin(pr.y * 4.5 + normNu * 5.0) * 0.35), 2.6);

    float vertFan = atan(abs(pr.y) + 0.08, pr.x);
    float triRays = pow(triWave(vertFan * (11.0 / PI) + u_base_flow_angle * 0.45 + normNu * 0.85), 3.4);

    float flameEnvelope = (0.42 + 0.68 * exp(-abs(pr.y) * 0.48)) * (0.45 + 0.55 * exp(-rOut * 0.28));
    float coreHalo = exp(-distEst * 5.5) * escaped;

    float cathedral = (0.64 * spire1 + 0.48 * spire2 + 0.26 * feather) * flameEnvelope
                    + 0.46 * triRays * (0.38 + 0.62 * spire1)
                    + 0.32 * coreHalo * (0.4 + 0.6 * spire2);

    vec3 darkForest    = vec3(0.00, 0.04, 0.015);
    vec3 deepEmerald   = vec3(0.00, 0.34, 0.14);
    vec3 vividEmerald  = vec3(0.04, 0.84, 0.34);
    vec3 neonLime      = vec3(0.58, 1.00, 0.14);
    vec3 tipChartreuse = vec3(0.92, 1.00, 0.66);

    vec3 witnessField = mix(darkForest, deepEmerald, smoothstep(0.04, 0.26, cathedral));
    witnessField = mix(witnessField, vividEmerald, smoothstep(0.24, 0.58, cathedral));
    witnessField = mix(witnessField, neonLime, smoothstep(0.55, 0.88, cathedral));
    witnessField = mix(witnessField, tipChartreuse, smoothstep(0.86, 1.24, cathedral));

    float diamondGlow = mix(1.0, 0.42, inDiamondVoid);
    offShellCol = witnessField * (mWitness * u_witness_gain * diamondGlow);

    if (u_ribbon_gain > 0.005) {
      offShellCol *= mix(1.0, 0.66, clamp(u_ribbon_gain * 0.55, 0.0, 0.45));

      float hypU = asinh(pr.x * 1.48) * 2.15 + sin(pr.y * 1.75 + u_base_flow_angle) * 0.82 + normNu * 2.1;
      float hypV = log(rOut + 0.16) * 3.05 - atan(pr.y, pr.x) * 1.35 + cos(pr.x * 1.8) * 0.62;
      float vPhase = vortexRingPhase * 0.82 * vortexSwirlAmt + u_time * 0.35;

      float d1 = abs(sin(hypU * 1.48 + hypV * 0.62 + vPhase));
      float d2 = abs(sin(hypU * 1.32 - hypV * 0.92 + 1.18 - vPhase * 0.78));
      float d3 = abs(cos(hypV * 1.58 + hypU * 0.52 + 0.42 + vPhase * 1.08));
      float d4 = abs(sin((hypU - hypV) * 1.22 + 2.25 - vPhase * 0.88));

      float rMagenta = exp(-d1 * d1 * 42.0) + 0.40 * exp(-d1 * d1 * 8.5);
      float rCyan    = exp(-d2 * d2 * 46.0) + 0.40 * exp(-d2 * d2 * 9.0);
      float rYellow  = exp(-d3 * d3 * 52.0) + 0.36 * exp(-d3 * d3 * 10.0);
      float rOrange  = exp(-d4 * d4 * 48.0) + 0.36 * exp(-d4 * d4 * 9.5);

      float arcMod = 0.72 + 0.28 * sin(hypV * 2.2 - hypU * 1.1);
      vec3 ribbons = vec3(0.0);
      ribbons += vec3(1.00, 0.10, 0.78) * rMagenta;
      ribbons += vec3(0.02, 0.94, 1.00) * rCyan;
      ribbons += vec3(1.00, 0.92, 0.14) * rYellow;
      ribbons += vec3(1.00, 0.42, 0.08) * rOrange;

      if (vortexSwirlAmt > 0.05) {
        float ringWave = pow(0.5 + 0.5 * cos(vortexRingPhase * 2.4 + hypU * 0.7), 3.6);
        vec3 vortexRainbow = opalescentPalette(vortexRingPhase * 0.22 + atan(pr.y, pr.x) / TAU + 0.15);
        ribbons += vortexRainbow * ringWave * (1.05 * vortexSwirlAmt);
      }

      float rStrength = u_ribbon_gain * mWitness * arcMod;
      offShellCol = offShellCol + ribbons * rStrength * 0.96;
    }
  }

  vec3 col = mix(onShellCol, offShellCol, smoothstep(0.02, 0.98, offShell));

  if (vortexSwirlAmt > 0.05 && u_ribbon_gain > 0.05) {
    float coreDist = length(p0 - u_vortex_center);
    float spiralGleam = exp(-coreDist * 2.6) * 0.26 * vortexSwirlAmt;
    col += opalescentPalette(vortexRingPhase * 0.34 + 0.22) * spiralGleam;
  }

  col = col / (1.0 + 0.16 * col);
  col = clamp(col, 0.0, 1.0);

  outColor = vec4(col, 1.0);
}`

export interface TileDescriptorUniforms {
  seed: [number, number]
  juliaMix: number
  cgaGrades: [number, number, number, number, number, number]
  degeneracy: number
  flowAngle: number
}

export interface TileDrawSpec {
  scissor: [number, number, number, number]
  viewport: [number, number, number, number]
  descriptor: TileDescriptorUniforms
  useDescriptorOverrides: boolean
}

export class SatoriWebGLRenderer {
  private canvas: HTMLCanvasElement
  private gl: WebGL2RenderingContext | null = null
  private ctx2d: CanvasRenderingContext2D | null = null
  private program: WebGLProgram | null = null
  private vao: WebGLVertexArrayObject | null = null
  private uniforms: Record<string, WebGLUniformLocation | null> = {}
  private modEnableArr = new Float32Array(9)
  private modWeightArr = new Float32Array(9)
  private cgaArr = new Float32Array(6)
  public isWebGL2 = false

  constructor(canvas: HTMLCanvasElement) {
    this.canvas = canvas
    this.init()
  }

  private init(): void {
    const gl = this.canvas.getContext('webgl2', {
      antialias: false,
      alpha: false,
      depth: false,
      stencil: false,
      preserveDrawingBuffer: false,
      powerPreference: 'high-performance',
    })

    if (!gl) {
      this.ctx2d = this.canvas.getContext('2d')
      this.isWebGL2 = false
      return
    }

    const compile = (type: number, src: string): WebGLShader | null => {
      const sh = gl.createShader(type)
      if (!sh) return null
      gl.shaderSource(sh, src)
      gl.compileShader(sh)
      if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) {
        gl.deleteShader(sh)
        return null
      }
      return sh
    }

    const vs = compile(gl.VERTEX_SHADER, SATORI_VERT_SRC)
    const fs = compile(gl.FRAGMENT_SHADER, SATORI_FRAG_SRC)
    if (!vs || !fs) {
      this.ctx2d = this.canvas.getContext('2d')
      this.isWebGL2 = false
      return
    }

    const program = gl.createProgram()
    if (!program) {
      this.ctx2d = this.canvas.getContext('2d')
      this.isWebGL2 = false
      return
    }

    gl.attachShader(program, vs)
    gl.attachShader(program, fs)
    gl.linkProgram(program)
    if (!gl.getProgramParameter(program, gl.LINK_STATUS)) {
      gl.deleteProgram(program)
      this.ctx2d = this.canvas.getContext('2d')
      this.isWebGL2 = false
      return
    }

    this.gl = gl
    this.program = program
    this.vao = gl.createVertexArray()
    this.isWebGL2 = true

    const uNames = [
      'u_resolution',
      'u_tile',
      'u_time',
      'u_seed',
      'u_julia_mix',
      'u_base_flow_angle',
      'u_master_chroma',
      'u_epsilon_chroma',
      'u_zoom',
      'u_pan',
      'u_render_scale',
      'u_cga_grades',
      'u_degeneracy',
      'u_witness_gain',
      'u_ribbon_gain',
      'u_striation_freq',
      'u_vortex_strength',
      'u_vortex_center',
      'u_horn_sharpness',
      'u_mod_enable',
      'u_mod_weight',
    ]
    for (const name of uNames) {
      this.uniforms[name] = gl.getUniformLocation(program, name)
    }
  }

  public resize(cssWidth: number, cssHeight: number, renderScale: number): void {
    const dpr = Math.min(typeof window !== 'undefined' ? window.devicePixelRatio || 1 : 1, 2) * renderScale
    const w = Math.max(2, Math.floor(cssWidth * dpr))
    const h = Math.max(2, Math.floor(cssHeight * dpr))
    if (this.canvas.width !== w || this.canvas.height !== h) {
      this.canvas.width = w
      this.canvas.height = h
    }
  }

  public render(
    tiles: TileDrawSpec[],
    params: SatoriShaderParams,
    modules: SatoriModuleConfig[],
    vortexCenter: [number, number],
    time: number
  ): void {
    if (!this.isWebGL2 || !this.gl || !this.program) {
      this.renderFallback2D(params, modules)
      return
    }

    const gl = this.gl
    const W = this.canvas.width
    const H = this.canvas.height

    for (let i = 0; i < 9; i++) {
      this.modEnableArr[i] = modules[i]?.enabled ? 1.0 : 0.0
      this.modWeightArr[i] = modules[i]?.weight ?? 0.5
    }

    gl.useProgram(this.program)
    gl.bindVertexArray(this.vao)
    gl.enable(gl.SCISSOR_TEST)

    for (const tile of tiles) {
      const [sx, sy, sw, sh] = tile.scissor
      const [vx, vy, vw, vh] = tile.viewport
      if (sw <= 0 || sh <= 0) continue

      gl.viewport(vx, vy, vw, vh)
      gl.scissor(sx, sy, sw, sh)

      const d = tile.descriptor
      for (let i = 0; i < 6; i++) {
        this.cgaArr[i] = d.cgaGrades[i] ?? 0.5
      }

      const seedX = tile.useDescriptorOverrides ? d.seed[0] : params.seedX
      const seedY = tile.useDescriptorOverrides ? d.seed[1] : params.seedY
      const juliaMix = tile.useDescriptorOverrides ? d.juliaMix : params.juliaMix
      const flowAngle = tile.useDescriptorOverrides
        ? params.baseFlowAngle + d.flowAngle * 0.45
        : params.baseFlowAngle
      const degen = Math.max(0.0, Math.min(0.98, d.degeneracy + params.degeneracyBias))

      gl.uniform2f(this.uniforms.u_resolution, W, H)
      gl.uniform4f(this.uniforms.u_tile, vx, vy, vw, vh)
      gl.uniform1f(this.uniforms.u_time, time)
      gl.uniform2f(this.uniforms.u_seed, seedX, seedY)
      gl.uniform1f(this.uniforms.u_julia_mix, juliaMix)
      gl.uniform1f(this.uniforms.u_base_flow_angle, flowAngle)
      gl.uniform1f(this.uniforms.u_master_chroma, params.masterChroma)
      gl.uniform1f(this.uniforms.u_epsilon_chroma, params.epsilonChroma)
      gl.uniform1f(this.uniforms.u_zoom, params.zoom)
      gl.uniform2f(this.uniforms.u_pan, params.panX, params.panY)
      gl.uniform1f(this.uniforms.u_render_scale, params.renderScale)
      gl.uniform1fv(this.uniforms.u_cga_grades, this.cgaArr)
      gl.uniform1f(this.uniforms.u_degeneracy, degen)
      gl.uniform1f(this.uniforms.u_witness_gain, params.witnessGain)
      gl.uniform1f(this.uniforms.u_ribbon_gain, params.ribbonGain)
      gl.uniform1f(this.uniforms.u_striation_freq, params.striationFreq)
      gl.uniform1f(this.uniforms.u_vortex_strength, params.vortexStrength)
      gl.uniform2f(this.uniforms.u_vortex_center, vortexCenter[0], vortexCenter[1])
      gl.uniform1f(this.uniforms.u_horn_sharpness, params.hornSharpness)
      gl.uniform1fv(this.uniforms.u_mod_enable, this.modEnableArr)
      gl.uniform1fv(this.uniforms.u_mod_weight, this.modWeightArr)

      gl.drawArrays(gl.TRIANGLES, 0, 3)
    }

    gl.disable(gl.SCISSOR_TEST)
  }

  private renderFallback2D(params: SatoriShaderParams, modules: SatoriModuleConfig[]): void {
    const ctx = this.ctx2d
    if (!ctx) return
    const w = this.canvas.width
    const h = this.canvas.height
    ctx.fillStyle = '#000000'
    ctx.fillRect(0, 0, w, h)

    const witnessOn = Boolean(modules[8]?.enabled) && params.witnessGain > 0.05
    if (witnessOn) {
      const grad = ctx.createRadialGradient(w * 0.5, h * 0.5, 20, w * 0.5, h * 0.5, w * 0.55)
      grad.addColorStop(0, 'rgba(130, 255, 60, 0.42)')
      grad.addColorStop(0.5, 'rgba(0, 190, 90, 0.24)')
      grad.addColorStop(1, 'rgba(0, 24, 12, 0.92)')
      ctx.fillStyle = grad
      ctx.fillRect(0, 0, w, h)
    }

    ctx.strokeStyle = params.masterChroma > 0.3 ? '#22e6ff' : '#cbd5e1'
    ctx.lineWidth = 2
    ctx.beginPath()
    ctx.ellipse(w * 0.5, h * 0.5, w * 0.14, h * 0.38, 0, 0, Math.PI * 2)
    ctx.stroke()

    ctx.fillStyle = '#94a3b8'
    ctx.font = '13px monospace'
    ctx.fillText('WebGL2 unavailable — 2D Fallback Active', 20, h - 56)
  }

  public dispose(): void {
    if (this.gl) {
      if (this.vao) this.gl.deleteVertexArray(this.vao)
      if (this.program) this.gl.deleteProgram(this.program)
    }
    this.gl = null
    this.program = null
    this.vao = null
  }
}
