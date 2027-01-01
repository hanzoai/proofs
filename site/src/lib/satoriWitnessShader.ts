/**
 * Satori Cayley-Dickson & Conformal Geometric Algebra Cl(4,1) WebGL2 Shader Engine.
 *
 * Implements 60fps GPU rendering of:
 *   - Wide horizontal winged alabaster-silk / sculpted porcelain Cayley-Dickson manifold
 *     with tilted vertical zero-divisor cleavage canyons and central concave hourglass void.
 *   - Luminous swirling 2D liquid mother-of-pearl / iridescent opal interior on pitch-black void.
 *   - Module 09: Off-Shell Witness Pullback transforming the void into monumental velvety
 *     obsidian-emerald cathedral flame-spires & blazing neon-emerald cleavage light shafts.
 *   - Seamless concentric silky emerald whirlpool + bold calligraphic neon-magenta / electric-cyan
 *     / solar-gold orbital ribbon arcs under interactive click-drag vortex warp.
 *   - Scissor-based Single, Split A/B Wipe, and 2x2 / 3x3 Uniform Cross-Model Matrix rendering
 *     on a single WebGL2 context with automatic Canvas 2D fallback.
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
  { id: 0, code: '01:', name: 'Spectral Fold', led: 'cyan', enabled: true, weight: 0.92 },
  { id: 1, code: '02:', name: 'Cl(4,1) Grades', led: 'cyan', enabled: true, weight: 0.90 },
  { id: 2, code: '03:', name: 'Hypergeometry', led: 'pink', enabled: true, weight: 0.96 },
  { id: 3, code: '04:', name: 'Cayley-Dickson', led: 'cyan', enabled: true, weight: 0.88 },
  { id: 4, code: '05:', name: 'Witt Null Cone', led: 'white', enabled: true, weight: 0.84 },
  { id: 5, code: '06:', name: 'Horn Boundary', led: 'cyan', enabled: true, weight: 0.86 },
  { id: 6, code: '07:', name: 'Fiber Residual', led: 'pink', enabled: true, weight: 0.78 },
  { id: 7, code: '08:', name: 'Joyal Species', led: 'white', enabled: true, weight: 0.68 },
  { id: 8, code: '09:', name: 'Witness Pullback', led: 'emerald', enabled: true, weight: 1.02 },
]

export const SATORI_SLIDER_DEFS: SatoriSliderDef[] = [
  // Row 1
  { key: 'masterChroma', label: 'Master Chroma', min: 0.0, max: 1.5, step: 0.01, defaultValue: 1.05 },
  { key: 'epsilonChroma', label: 'Epsilon Chroma', min: 0.0, max: 1.5, step: 0.01, defaultValue: 0.90 },
  { key: 'juliaMix', label: 'Julia Mix', min: 0.0, max: 1.0, step: 0.01, defaultValue: 0.85 },
  { key: 'baseFlowAngle', label: 'Base-Flow Angle', min: -3.14, max: 3.14, step: 0.01, defaultValue: 0.0 },
  // Row 2
  { key: 'seedX', label: 'Julia Seed x0', min: -0.65, max: 0.35, step: 0.002, defaultValue: -0.185 },
  { key: 'seedY', label: 'Julia Seed y0', min: -0.45, max: 0.45, step: 0.002, defaultValue: 0.018 },
  { key: 'zoom', label: 'Camera Zoom', min: 0.45, max: 3.2, step: 0.01, defaultValue: 0.96 },
  { key: 'renderScale', label: 'Render Scale', min: 0.5, max: 2.0, step: 0.05, defaultValue: 1.0 },
  // Row 3
  { key: 'witnessGain', label: 'Witness Pullback', min: 0.0, max: 1.6, step: 0.01, defaultValue: 1.08, emerald: true },
  { key: 'ribbonGain', label: 'Pullback Ribbons', min: 0.0, max: 1.6, step: 0.01, defaultValue: 0.0 },
  { key: 'striationFreq', label: 'Spectral Striation', min: 0.3, max: 2.0, step: 0.01, defaultValue: 1.05 },
  { key: 'vortexStrength', label: 'Vortex Warp', min: -2.2, max: 2.2, step: 0.01, defaultValue: 0.0 },
  // Row 4
  { key: 'degeneracyBias', label: 'Zero-Divisor Bias', min: -0.4, max: 0.7, step: 0.01, defaultValue: 0.0 },
  { key: 'hornSharpness', label: 'Horn Sharpness', min: 0.3, max: 2.0, step: 0.01, defaultValue: 1.10 },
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
        masterChroma: 0.0,
        epsilonChroma: 0.2,
        witnessGain: 0.0,
        ribbonGain: 0.0,
        vortexStrength: 0.0,
        striationFreq: 1.05,
        zoom: 1.0,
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
        masterChroma: 1.02,
        epsilonChroma: 0.85,
        witnessGain: 0.0,
        ribbonGain: 0.0,
        vortexStrength: 0.0,
        striationFreq: 1.05,
        zoom: 1.0,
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
        masterChroma: 1.05,
        epsilonChroma: 0.90,
        witnessGain: 1.08,
        ribbonGain: 0.0,
        vortexStrength: 0.0,
        striationFreq: 1.05,
        zoom: 0.96,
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
      masterChroma: 1.08,
      epsilonChroma: 0.95,
      witnessGain: 1.06,
      ribbonGain: 1.15,
      vortexStrength: 1.18,
      striationFreq: 1.05,
      zoom: 0.96,
      panX: 0.0,
      panY: 0.0,
    },
    moduleOverrides: {
      2: { enabled: true },
      8: { enabled: true, weight: 1.04 },
    },
    vortexCenter: [-0.22, 0.16],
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

mat2 rot2(float a) {
  float c = cos(a), s = sin(a);
  return mat2(c, -s, s, c);
}

vec2 cmul(vec2 a, vec2 b) {
  return vec2(a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x);
}

float triRidge(float x) {
  return 1.0 - abs(fract(x) * 2.0 - 1.0);
}

float spow(float x, float e) {
  if (x <= 1e-6) return 0.0;
  return pow(x, e);
}

float sq(float x) {
  return x * x;
}

float hash21(vec2 p) {
  p = fract(p * vec2(123.34, 456.21));
  p += dot(p, p + 45.32);
  return fract(p.x * p.y);
}

float vnoise(vec2 p) {
  vec2 i = floor(p);
  vec2 f = fract(p);
  vec2 u = f * f * (3.0 - 2.0 * f);
  float a = hash21(i);
  float b = hash21(i + vec2(1.0, 0.0));
  float c = hash21(i + vec2(0.0, 1.0));
  float d = hash21(i + vec2(1.0, 1.0));
  return mix(mix(a, b, u.x), mix(c, d, u.x), u.y);
}

float fbm2(vec2 p) {
  float v = 0.0;
  float amp = 0.5;
  mat2 m = mat2(0.80, 0.60, -0.60, 0.80);
  for (int i = 0; i < 4; i++) {
    v += amp * vnoise(p);
    p = m * p * 2.05;
    amp *= 0.5;
  }
  return v;
}

vec3 motherOfPearlPalette(float t, float epsShift) {
  vec3 cAqua   = vec3(0.14, 0.96, 0.88);
  vec3 cMint   = vec3(0.28, 1.00, 0.54);
  vec3 cGold   = vec3(1.00, 0.86, 0.28);
  vec3 cRose   = vec3(1.00, 0.36, 0.80);
  vec3 cViolet = vec3(0.68, 0.46, 1.00);
  vec3 cSky    = vec3(0.28, 0.80, 1.00);

  float f = fract(t + 0.14 * epsShift) * 6.0;
  vec3 col = cAqua;
  if (f < 1.0) {
    col = mix(cAqua, cMint, smoothstep(0.0, 1.0, f));
  } else if (f < 2.0) {
    col = mix(cMint, cGold, smoothstep(0.0, 1.0, f - 1.0));
  } else if (f < 3.0) {
    col = mix(cGold, cRose, smoothstep(0.0, 1.0, f - 2.0));
  } else if (f < 4.0) {
    col = mix(cRose, cViolet, smoothstep(0.0, 1.0, f - 3.0));
  } else if (f < 5.0) {
    col = mix(cViolet, cSky, smoothstep(0.0, 1.0, f - 4.0));
  } else {
    col = mix(cSky, cAqua, smoothstep(0.0, 1.0, f - 5.0));
  }
  return mix(col, vec3(0.98, 0.96, 1.00), 0.12);
}

vec3 vortexRibbonPalette(float t) {
  vec3 cMag   = vec3(1.00, 0.14, 0.68);
  vec3 cCoral = vec3(1.00, 0.50, 0.22);
  vec3 cGold  = vec3(1.00, 0.84, 0.24);
  vec3 cCyan  = vec3(0.06, 0.94, 1.00);
  vec3 cOrch  = vec3(0.92, 0.24, 0.88);

  float f = fract(t) * 5.0;
  if (f < 1.0) return mix(cMag, cCoral, smoothstep(0.0, 1.0, f));
  if (f < 2.0) return mix(cCoral, cGold, smoothstep(0.0, 1.0, f - 1.0));
  if (f < 3.0) return mix(cGold, cCyan, smoothstep(0.0, 1.0, f - 2.0));
  if (f < 4.0) return mix(cCyan, cOrch, smoothstep(0.0, 1.0, f - 3.0));
  return mix(cOrch, cMag, smoothstep(0.0, 1.0, f - 4.0));
}

float wingFeatheredHeight(
  float x,
  float sideSign,
  vec2 seed,
  vec4 blades,
  float hornSharp,
  float orbitMod
) {
  float ax = abs(x);
  float asym = 1.0 + 0.07 * sign(x) * sin(seed.x * 4.5 + blades.y * 2.5);

  float hSpine = 0.66 * exp(-spow(ax / 0.36, 2.5));
  float hBroadWing = 0.43 * asym * exp(-spow(abs(ax - 0.54) / 0.44, 2.2));
  float hOuterWing = 0.29 * exp(-spow(abs(ax - 0.94) / 0.28, 2.1));
  float baseEnv = max(hSpine, max(hBroadWing, hOuterWing));

  float tipMask = 1.0 - smoothstep(1.06, 1.30, ax);
  baseEnv *= tipMask;

  float ph = seed.x * 3.1 + sideSign * 1.27 + blades.y * 1.7;
  float r1 = triRidge(x * 3.6 + ph * 0.45);
  float r2 = triRidge(x * 8.8 - seed.y * 2.9 + sideSign * 0.83);
  float r3 = triRidge(x * 21.0 + blades.z * 3.1 - sideSign * 1.71);
  float r4 = triRidge(x * 48.0 + blades.w * 4.2 + sideSign * 2.19);
  float r5 = triRidge(x * 98.0 - ph * 1.15);

  float spikes = 0.30 * r1 + 0.28 * r2 + 0.21 * r3 + 0.14 * r4 + 0.07 * r5;
  spikes = spow(spikes, 0.72 + 0.32 * clamp(hornSharp, 0.3, 1.8));

  float crown = exp(-spow(ax / 0.22, 2.2)) * 0.16 * spow(triRidge(x * 11.5 + sideSign * 0.45), 1.3);
  return baseEnv * (0.58 + 0.62 * spikes + 0.10 * orbitMod) + crown * tipMask;
}

float sculptureHeightField(
  vec2 p,
  float xs,
  vec2 seed,
  vec4 blades,
  float drapery,
  float flowPhase,
  float striaFreq,
  float mFold,
  float mAssoc
) {
  float ax = abs(xs);
  float inCenter = 1.0 - smoothstep(0.21, 0.28, ax);
  float inWings = smoothstep(0.21, 0.29, ax);

  float d1 = sin(p.y * 5.4 + 1.4 * cos(xs * 7.2 + seed.x * 2.5) + drapery * 2.6);
  float d2 = cos(xs * 6.0 - p.y * 4.2 + flowPhase * 1.8 + blades.y * 2.0);
  float d3 = sin((xs * xs * 1.5 - p.y * p.y) * 11.0 + drapery * 2.2);
  float smoothPorcelain = (0.46 * d1 + 0.34 * d2 + 0.20 * d3) * (0.45 + 0.55 * mAssoc);

  float fanX = xs * (1.0 + 0.20 * abs(p.y)) + 0.014 * sin(p.y * 3.8 + drapery * 1.8);
  float f1 = triRidge(fanX * (15.0 * striaFreq) + 0.26 * drapery);
  float f2 = triRidge(fanX * (36.0 * striaFreq) - 0.42 * flowPhase + 0.09 * p.y);
  float f3 = vnoise(vec2(fanX * (64.0 * striaFreq), p.y * 4.5));
  float crownFeather = smoothstep(0.30, 0.56, abs(p.y)) * inCenter;
  float wingSilk = (0.44 * spow(f1, 0.88) + 0.36 * spow(f2, 1.15) + 0.20 * f3) * (0.35 + 0.65 * mFold);

  float macroCurve = 0.34 * exp(-dot(p * vec2(0.76, 1.04), p * vec2(0.76, 1.04)));

  return macroCurve
       + inCenter * (0.34 * smoothPorcelain + 0.20 * crownFeather * wingSilk)
       + inWings  * (0.44 * wingSilk + 0.14 * smoothPorcelain);
}

float cleavageCanyonMask(vec2 p, float xs, vec4 blades, float degeneracy, float mFold) {
  float degExpand = 1.0 + 3.2 * spow(clamp(degeneracy, 0.0, 1.0), 1.25);
  float foldAmt = 0.35 + 0.65 * mFold;

  float xLeft  = -0.252 + 0.004 * sin(p.y * 2.2 + blades.y * 2.0);
  float xRight =  0.246 - 0.004 * cos(p.y * 2.0 + blades.z * 2.0);
  float wPrimary = (0.022 + 0.004 * smoothstep(-0.4, 0.5, p.y)) * degExpand * foldAmt;

  float cutL = 1.0 - smoothstep(wPrimary * 0.78, wPrimary * 1.06, abs(xs - xLeft));
  float cutR = 1.0 - smoothstep(wPrimary * 0.78, wPrimary * 1.06, abs(xs - xRight));

  float xL2 = -0.54 + 0.003 * sin(p.y * 2.8);
  float xR2 =  0.53 - 0.003 * cos(p.y * 2.6);
  float wSec = 0.0085 * degExpand * foldAmt;
  float cutL2 = 1.0 - smoothstep(wSec * 0.72, wSec * 1.12, abs(xs - xL2));
  float cutR2 = 1.0 - smoothstep(wSec * 0.72, wSec * 1.12, abs(xs - xR2));

  float xL3 = -0.86 + 0.003 * cos(p.y * 3.4);
  float xR3 =  0.84 - 0.003 * sin(p.y * 3.2);
  float wTri = 0.0055 * degExpand * foldAmt;
  float cutL3 = 1.0 - smoothstep(wTri * 0.68, wTri * 1.18, abs(xs - xL3));
  float cutR3 = 1.0 - smoothstep(wTri * 0.68, wTri * 1.18, abs(xs - xR3));

  float cut = max(max(cutL, cutR), max(max(cutL2, cutR2), max(cutL3, cutR3)));

  if (degeneracy > 0.24) {
    float fracAmt = smoothstep(0.24, 0.88, degeneracy);
    float crackA = 1.0 - smoothstep(0.0, 0.055 * fracAmt, abs(fract((xs + 0.04 * sin(p.y * 6.0)) * 3.2) - 0.5) * 0.31);
    float nFrac = fbm2(vec2(xs * 5.8, p.y * 3.4) + vec2(blades.z * 3.0, blades.w * 2.0));
    float cavity = smoothstep(0.72 - 0.44 * fracAmt, 0.52 - 0.40 * fracAmt, nFrac);
    cut = max(cut, max(crackA * 0.92, cavity * 0.96) * fracAmt);
  }
  return clamp(cut, 0.0, 1.0);
}

vec2 evalCrystalSpire(
  float x,
  float ay,
  float cx,
  float halfWidth,
  float baseY,
  float tipY,
  float powerShape
) {
  float yProg = clamp((ay - baseY) / max(tipY - baseY, 0.08), 0.0, 1.25);
  float taper = spow(1.0 - yProg, powerShape);
  float shardStep = 1.0 + 0.055 * spow(triRidge(ay * 7.5 + cx * 13.0), 2.2) * (1.0 - 0.65 * yProg);
  float w = max(halfWidth * taper * shardStep, 0.0);

  float dx = x - cx;
  float adx = abs(dx);
  float distIn = w - adx;

  float mask = smoothstep(-0.008, 0.012, distIn) * smoothstep(baseY - 0.06, baseY + 0.08, ay);

  float uFacet = clamp(dx / max(w, 0.012), -1.0, 1.0);
  float facetLight = smoothstep(-0.9, 0.9, uFacet);
  float spineHighlight = exp(-abs(uFacet) * 4.5) * 0.28;
  float neonRim = exp(-max(distIn, 0.0) * 26.0) * mask;
  float baseGlow = smoothstep(0.0, 0.78, 1.0 - yProg) * 0.26;
  float verticalSilk = 0.055 * triRidge(dx * 34.0 + ay * 0.9) * (1.0 - 0.4 * yProg);

  float shade = clamp(
    0.16 + 0.34 * facetLight + spineHighlight + 0.56 * neonRim + baseGlow + verticalSilk,
    0.0, 1.35
  );
  return vec2(mask, shade);
}

vec4 evalCinemaRibbon(
  vec2 dv,
  float rx,
  float ry,
  float rotAng,
  float width,
  float arcCenterAng,
  float arcHalfSpan,
  float palOffset,
  float palSpeed,
  float warpWave
) {
  vec2 q = rot2(rotAng) * dv;
  float rawAng = atan(q.y, q.x);
  q *= 1.0 + warpWave * (0.042 * sin(rawAng * 2.0 + palOffset * 6.0) + 0.022 * cos(rawAng * 3.0));

  vec2 qe = q / vec2(rx, ry);
  float rE = length(qe);
  float dist = abs(rE - 1.0) * min(rx, ry);

  float ang = atan(qe.y, qe.x);
  float dAng = abs(atan(sin(ang - arcCenterAng), cos(ang - arcCenterAng)));
  float crescent = 1.0 - smoothstep(arcHalfSpan * 0.28, arcHalfSpan, dAng);
  float localW = width * (0.22 + 0.78 * spow(crescent, 0.75));

  float body = (1.0 - smoothstep(localW * 0.45, localW, dist)) * smoothstep(0.02, 0.16, crescent);
  float glow = exp(-dist / max(localW * 2.3, 0.012)) * 0.34 * crescent;

  float across = clamp((rE - 1.0) * min(rx, ry) / max(localW, 0.005), -1.0, 1.0);
  float silkBand = 0.86 + 0.14 * cos(across * 5.0 + ang * 2.0);

  vec3 col = vortexRibbonPalette(palOffset + ang * palSpeed / TAU);
  float highlight = spow(1.0 - abs(across), 2.4) * body;
  col = mix(col * silkBand, vec3(1.0, 0.96, 0.98), 0.22 * highlight);

  return vec4(col * (body * 1.15 + glow), clamp(body * 0.88 + glow * 0.42, 0.0, 1.0));
}

vec3 evaluateSatoriCore(
  vec2 p0,
  float time,
  vec2 seed,
  float juliaMix,
  float baseFlowAngle,
  float masterChroma,
  float epsilonChroma,
  vec4 blades,
  float degeneracy,
  float striationFreq,
  float hornSharpness,
  float mOrbit,
  float mFold,
  float mAssoc,
  float mChroma,
  float mWitness,
  float mRibbon,
  float mLattice,
  float vortexAmt,
  vec2 vortexCenter
) {
  vec2 p = rot2(baseFlowAngle * 0.32) * p0;

  float absVortex = abs(vortexAmt);
  vec2 dv0 = p - vortexCenter;
  float rVortex = length(dv0);
  float angVortex = atan(dv0.y, dv0.x);

  if (absVortex > 0.001) {
    float swirlEnv = 0.30 + 0.70 * exp(-rVortex * 0.30);
    float swirl = vortexAmt * (2.65 / (0.34 + rVortex * 0.72)) * swirlEnv;
    float smoothRipple = 1.0 + 0.030 * sin(log(rVortex + 0.14) * 7.0 - angVortex - time * 0.5) * clamp(absVortex, 0.0, 1.4);
    float newAng = angVortex + swirl;
    p = vortexCenter + vec2(cos(newAng), sin(newAng)) * (rVortex * smoothRipple);
  }

  float shearAmt = 0.155;
  float xs = p.x + shearAmt * p.y;
  vec2 ps = vec2(xs, p.y);

  vec2 z = vec2(xs * 1.12, p.y * 1.38);
  vec2 w = vec2(p.y * 0.45 - 0.18 * blades.z, -xs * 0.42 + 0.16 * blades.y);
  vec2 cBase = vec2(-0.56, 0.34) + seed * 0.48;
  vec2 c = mix(z * 0.65 + vec2(-0.26, 0.14), cBase, clamp(juliaMix, 0.0, 1.0));
  c += 0.015 * vec2(cos(time * 0.25 + blades.x * 3.0), sin(time * 0.20 + blades.w * 3.0));

  float draperyAcc = 0.0;
  float flowAcc = 0.0;
  float swirlColorAcc = 0.0;
  float orbitNorm = 0.0;

  const int MAX_ITER = 28;
  for (int i = 0; i < MAX_ITER; i++) {
    float fi = float(i);
    vec2 z2 = cmul(z, z);
    vec2 assoc = vec2(
      z.x * w.y - z.y * w.x,
      z.x * w.x + z.y * w.y
    ) * (0.085 + 0.12 * blades.z + 0.18 * degeneracy);

    vec2 zNext = z2 + c + assoc * (0.35 + 0.65 * mAssoc);
    vec2 wNext = 0.66 * w + 0.28 * vec2(
      sin(zNext.y * 2.1 + blades.x * 2.2),
      cos(zNext.x * 2.1 + blades.w * 2.2)
    );

    float r2 = dot(zNext, zNext);
    float decay = exp(-fi * 0.15);
    draperyAcc += exp(-1.05 * abs(zNext.x * zNext.y)) * decay;
    float angZ = atan(zNext.y, zNext.x + 1e-5);
    flowAcc += sin(angZ * 2.0 + sqrt(r2) * 1.4) * decay;
    swirlColorAcc += (0.5 + 0.5 * cos(angZ * 1.5 - log(r2 + 0.25) * 1.6)) * decay;
    orbitNorm += decay;

    z = zNext;
    w = wNext;
    if (r2 > 28.0) {
      break;
    }
  }

  float drapery = draperyAcc / max(orbitNorm, 1e-4);
  float flowPhase = flowAcc / max(orbitNorm, 1e-4);
  float swirlColor = swirlColorAcc / max(orbitNorm, 1e-4);
  float orbitEdgeMod = clamp(drapery * 1.35 - 0.32, -0.22, 0.32);

  float sideSign = p.y >= 0.0 ? 1.0 : -1.0;
  float edgeY = wingFeatheredHeight(xs, sideSign, seed, blades, hornSharpness, orbitEdgeMod);
  float distToWing = edgeY - abs(p.y);
  float wingSilhouette = smoothstep(-0.010, 0.009, distToWing) * smoothstep(0.018, 0.048, edgeY) * mOrbit;
  float wingHalo = exp(-max(-distToWing, 0.0) * 24.0) * smoothstep(0.012, 0.045, edgeY) * mOrbit;

  float cleavageCut = cleavageCanyonMask(p, xs, blades, degeneracy, mFold);

  float degScale = 1.0 + 0.52 * clamp(degeneracy, 0.0, 1.0);
  float ayH = abs(p.y);
  float axH = abs(xs);
  float waistCurve = (0.066 + 0.140 * spow(clamp(ayH / 0.22, 0.0, 1.5), 1.75)) * degScale;
  float capCurve = (0.215 - 0.18 * axH - 0.045 * cos(xs * 13.0)) * degScale;
  float dSide = axH - waistCurve;
  float dCap = ayH - capCurve;
  float inHourglass = (1.0 - smoothstep(-0.012, 0.012, dSide)) * (1.0 - smoothstep(-0.014, 0.012, dCap));
  float hourglassRim = exp(-abs(max(dSide, dCap)) * 42.0) * smoothstep(0.24, 0.02, axH);

  float veinPath = abs(axH - (0.078 + 0.43 * ayH + 0.016 * sin(ayH * 24.0 + seed.x * 3.0)));
  float cornerVeins = (1.0 - smoothstep(0.0015, 0.0075, veinPath))
                    * smoothstep(0.11, 0.17, ayH) * (1.0 - smoothstep(0.26, 0.36, ayH))
                    * smoothstep(0.23, 0.16, axH);

  float solidCrystal = wingSilhouette * (1.0 - cleavageCut);
  float chromaVis = clamp(mChroma * masterChroma, 0.0, 1.0);
  float apertureDarken = mix(0.84, 0.0, chromaVis);
  apertureDarken = mix(apertureDarken, 0.98, smoothstep(0.32, 0.82, degeneracy));

  float corePresenceGate = solidCrystal * (1.0 - smoothstep(0.12, 0.72, absVortex) * step(0.005, mWitness));
  vec3 crystalColor = vec3(0.0);
  vec3 opalSwirl = vec3(0.75, 0.85, 0.92);
  float inCenter = 1.0 - smoothstep(0.20, 0.28, abs(xs));

  if (corePresenceGate > 0.004 || wingHalo > 0.01) {
    float h0 = sculptureHeightField(p, xs, seed, blades, drapery, flowPhase, striationFreq, mFold, mAssoc);
    float eps = 0.0045;
    float hx = sculptureHeightField(p + vec2(eps, 0.0), xs + eps, seed, blades, drapery, flowPhase, striationFreq, mFold, mAssoc);
    float hy = sculptureHeightField(p + vec2(0.0, eps), xs + shearAmt * eps, seed, blades, drapery, flowPhase, striationFreq, mFold, mAssoc);
    vec3 N = normalize(vec3(-(hx - h0) * 18.0, -(hy - h0) * 18.0, 1.0));

    vec3 L1 = normalize(vec3(-0.44, 0.54, 0.72));
    vec3 L2 = normalize(vec3(0.56, -0.22, 0.80));
    vec3 V  = vec3(0.0, 0.0, 1.0);
    float diff1 = max(dot(N, L1), 0.0);
    float diff2 = max(dot(N, L2), 0.0);
    float spec  = spow(max(dot(N, normalize(L1 + V)), 0.0), 16.0);
    float fresnel = spow(1.0 - max(dot(N, V), 0.0), 2.1);

    float edgeAO = smoothstep(0.0, 0.042, distToWing) * (1.0 - 0.30 * cleavageCut);

    vec3 shadowTone   = vec3(0.36, 0.35, 0.38);
    vec3 midAlabaster = vec3(0.83, 0.81, 0.82);
    vec3 hiPearl      = vec3(0.98, 0.97, 0.99);

    float lit = clamp(0.26 + 0.56 * diff1 + 0.22 * diff2 + 0.16 * h0, 0.0, 1.28);
    vec3 alabaster = mix(shadowTone, midAlabaster, smoothstep(0.18, 0.76, lit));
    alabaster = mix(alabaster, hiPearl, smoothstep(0.74, 1.15, lit + 0.28 * spec));
    alabaster += vec3(0.12, 0.13, 0.16) * fresnel;
    vec3 centerPorcelain = mix(vec3(0.66, 0.65, 0.68), vec3(0.94, 0.92, 0.93), smoothstep(0.24, 0.92, lit));
    alabaster = mix(alabaster, centerPorcelain, inCenter * 0.58);
    alabaster *= (0.76 + 0.24 * edgeAO);

    vec3 hourglassCol = vec3(0.14, 0.14, 0.16) * (0.65 + 0.35 * diff1) * (1.0 - 0.92 * smoothstep(0.28, 0.82, degeneracy));
    alabaster = mix(alabaster, hourglassCol, inHourglass * apertureDarken);
    alabaster *= (1.0 - 0.55 * cornerVeins * (1.0 - 0.85 * chromaVis));
    alabaster += vec3(0.14, 0.14, 0.16) * hourglassRim * (1.0 - inHourglass) * (1.0 - chromaVis) * 0.45;

    crystalColor = alabaster;

    if (chromaVis > 0.005) {
      vec2 opalCoord = ps * vec2(2.35, 2.75) + vec2(drapery * 1.4, flowPhase * 1.2);
      vec2 warpQ = vec2(
        fbm2(opalCoord + vec2(1.7, 9.2) + time * 0.03),
        fbm2(opalCoord + vec2(8.3, 2.8) - time * 0.025)
      );
      vec2 warpR = vec2(
        fbm2(opalCoord + 2.4 * warpQ + vec2(seed.x * 2.5, blades.y * 2.0)),
        fbm2(opalCoord + 2.4 * warpQ + vec2(seed.y * 2.5, blades.z * 2.0))
      );
      float marble = fbm2(opalCoord + 2.2 * warpR);

      float opalPhase = marble * 2.25
        + swirlColor * 1.30
        + drapery * 0.95
        + 0.48 * sin(warpR.x * 5.4 - warpR.y * 4.6)
        + 0.34 * epsilonChroma * (warpQ.x - warpQ.y)
        + time * 0.03;

      vec3 opalA = motherOfPearlPalette(opalPhase, epsilonChroma);
      vec3 opalB = motherOfPearlPalette(opalPhase * 1.42 + 0.34, -epsilonChroma * 0.5);
      opalSwirl = mix(opalA, opalB, smoothstep(0.22, 0.82, warpR.y));

      float coreDist = length(vec2(xs * 0.85, p.y * 1.15));
      float opalReach = mix(0.48, 0.88, clamp(epsilonChroma * 0.72, 0.0, 1.0));
      float coreIntensity = exp(-spow(coreDist / opalReach, 2.0));
      float featherEdgeFade = smoothstep(0.0, 0.16, distToWing);
      float vividWeight = clamp((0.18 + 0.82 * coreIntensity) * (0.48 + 0.52 * featherEdgeFade), 0.0, 1.0);

      float opalVeins = smoothstep(0.28, 0.78, sin(opalPhase * TAU * 1.25) * 0.5 + 0.5);
      vec3 vividOpal = opalSwirl * (0.64 + 0.44 * lit + 0.18 * opalVeins) + vec3(0.98, 0.97, 1.0) * (0.18 * spec + 0.10 * fresnel);
      vec3 pastelTip = mix(alabaster * 1.05, opalSwirl * (0.86 + 0.22 * lit), 0.34);
      vec3 opalShaded = mix(pastelTip, vividOpal, vividWeight);
      crystalColor = mix(alabaster, opalShaded, chromaVis);
    }
  }

  vec3 haloTint = mix(vec3(0.76, 0.77, 0.80), opalSwirl * 0.92, chromaVis * 0.65);
  vec3 col = crystalColor * solidCrystal + haloTint * wingHalo * (1.0 - solidCrystal) * (1.0 - cleavageCut * 0.88) * 0.22;

  if (mWitness > 0.005) {
    float vortexSoft = smoothstep(0.18, 0.92, absVortex);
    float ay = abs(p.y);
    float sgnY = p.y >= 0.0 ? 1.0 : -1.0;

    vec3 cathedral = vec3(0.0);
    if (vortexSoft < 0.995) {
      float shaftL = exp(-sq((xs + 0.25) / 0.16));
      float shaftR = exp(-sq((xs - 0.24) / 0.16));
      float centerAura = exp(-dot(vec2(xs * 0.68, p.y * 0.80), vec2(xs * 0.68, p.y * 0.80)));
      float wingLight = exp(-max(-distToWing, 0.0) * 4.5) * smoothstep(0.02, 0.06, edgeY);
      float horizHeart = exp(-sq(p.y / 0.28)) * exp(-sq(xs / 1.45)) * 0.42;

      float radiant = clamp(
        0.15 + 0.68 * centerAura + 0.92 * max(shaftL, shaftR) * exp(-ay * 0.48) + 0.38 * wingLight + horizHeart,
        0.0, 1.55
      );

      vec3 deepForest  = vec3(0.012, 0.11, 0.018);
      vec3 richEmerald = vec3(0.045, 0.44, 0.072);
      vec3 neonEmerald = vec3(0.09, 0.94, 0.15);
      vec3 acidLime    = vec3(0.38, 1.00, 0.20);
      vec3 brightMint  = vec3(0.76, 1.00, 0.60);

      cathedral = mix(deepForest, richEmerald, smoothstep(0.08, 0.52, radiant));
      cathedral = mix(cathedral, neonEmerald, smoothstep(0.48, 0.94, radiant));
      cathedral = mix(cathedral, acidLime, smoothstep(0.92, 1.38, radiant));

      float topShift = sgnY * 0.045 + seed.x * 0.07;

      vec2 b1 = evalCrystalSpire(xs, ay, -0.44 + topShift, 0.24, -0.02, 1.26, 0.86);
      vec2 b2 = evalCrystalSpire(xs, ay,  0.42 - topShift, 0.25, -0.02, 1.28, 0.84);
      vec2 b3 = evalCrystalSpire(xs, ay, -0.96 + topShift, 0.28, -0.04, 1.18, 0.90);
      vec2 b4 = evalCrystalSpire(xs, ay,  0.94 - topShift, 0.28, -0.04, 1.20, 0.90);
      vec2 b5 = evalCrystalSpire(xs, ay,  0.00 + topShift * 0.4, 0.19, 0.16, 1.14, 0.84);

      float mBack = max(max(b1.x, b2.x), max(max(b3.x, b4.x), b5.x));
      float sBack = max(max(b1.x * b1.y, b2.x * b2.y), max(max(b3.x * b3.y, b4.x * b4.y), b5.x * b5.y));
      vec3 colBack = mix(vec3(0.022, 0.24, 0.032), vec3(0.11, 0.76, 0.12), smoothstep(0.10, 0.90, sBack));
      colBack += acidLime * spow(sBack - 0.72, 1.6) * 0.68;

      vec2 m1 = evalCrystalSpire(xs, ay, -0.64 - topShift * 0.6, 0.26, 0.02, 1.22, 0.94);
      vec2 m2 = evalCrystalSpire(xs, ay,  0.62 + topShift * 0.6, 0.27, 0.02, 1.24, 0.92);
      vec2 m3 = evalCrystalSpire(xs, ay, -0.35 + topShift * 0.3, 0.15, 0.18, 1.10, 0.82);
      vec2 m4 = evalCrystalSpire(xs, ay,  0.35 - topShift * 0.3, 0.15, 0.18, 1.08, 0.82);
      vec2 m5 = evalCrystalSpire(xs, ay, -1.24, 0.34, -0.04, 1.20, 0.98);
      vec2 m6 = evalCrystalSpire(xs, ay,  1.22, 0.34, -0.04, 1.20, 0.98);

      float mMid = max(max(m1.x, m2.x), max(max(m3.x, m4.x), max(m5.x, m6.x)));
      float sMid = max(max(m1.x * m1.y, m2.x * m2.y), max(max(m3.x * m3.y, m4.x * m4.y), max(m5.x * m5.y, m6.x * m6.y)));
      vec3 colMid = mix(vec3(0.014, 0.16, 0.022), vec3(0.085, 0.52, 0.085), smoothstep(0.08, 0.84, sMid));
      colMid = mix(colMid, neonEmerald, smoothstep(0.74, 1.16, sMid));

      vec2 f1 = evalCrystalSpire(xs, ay, -0.84 + topShift * 0.4, 0.25, 0.14, 1.08, 1.04);
      vec2 f2 = evalCrystalSpire(xs, ay,  0.82 - topShift * 0.4, 0.25, 0.14, 1.10, 1.04);
      vec2 f3 = evalCrystalSpire(xs, ay, -1.48, 0.36, 0.02, 1.16, 1.02);
      vec2 f4 = evalCrystalSpire(xs, ay,  1.46, 0.36, 0.02, 1.16, 1.02);

      float mFore = max(max(f1.x, f2.x), max(f3.x, f4.x));
      float sFore = max(max(f1.x * f1.y, f2.x * f2.y), max(f3.x * f3.y, f4.x * f4.y));
      vec3 colFore = mix(vec3(0.010, 0.095, 0.015), vec3(0.06, 0.34, 0.055), smoothstep(0.08, 0.84, sFore));
      colFore += neonEmerald * spow(sFore - 0.80, 1.8) * 0.52;

      float shaftClear = 1.0 - 0.86 * max(exp(-sq((xs + 0.25) / 0.065)), exp(-sq((xs - 0.24) / 0.065)));
      cathedral = mix(cathedral, colBack, mBack * 0.80 * shaftClear);
      cathedral = mix(cathedral, colMid,  mMid  * 0.88 * shaftClear);
      cathedral = mix(cathedral, colFore, mFore * 0.84);

      float beam = max(exp(-sq((xs + 0.25) / 0.058)), exp(-sq((xs - 0.24) / 0.058))) * exp(-ay * 0.45);
      cathedral += mix(neonEmerald, brightMint, 0.24) * beam * 0.65;
    }

    if (vortexSoft > 0.005) {
      float logR = log(rVortex + 0.12);
      float twistAng = angVortex + vortexAmt * (1.85 / (0.38 + rVortex * 0.72));
      vec2 swirlUV = vec2(cos(twistAng), sin(twistAng)) * (0.45 + rVortex * 1.65);

      float sw1 = 0.5 + 0.5 * sin(logR * 7.2 - angVortex * 2.0 - time * 0.55 + 0.55 * sin(logR * 3.0 + angVortex * 1.0));
      float sw2 = 0.5 + 0.5 * cos(logR * 12.5 - angVortex * 3.0 + 0.9 * drapery);
      float sw3 = fbm2(swirlUV * 1.65 + vec2(time * 0.04, -time * 0.03));
      float fineSilk = 0.5 + 0.5 * sin(logR * 26.0 - angVortex * 2.0 + sw3 * 4.5);

      float silkFlow = clamp(0.42 * sw1 + 0.26 * sw2 + 0.24 * sw3 + 0.14 * fineSilk, 0.0, 1.15);

      vec3 vDeep   = vec3(0.018, 0.17, 0.024);
      vec3 vLush   = vec3(0.075, 0.52, 0.088);
      vec3 vBright = vec3(0.20, 0.84, 0.15);
      vec3 vLime   = vec3(0.48, 0.98, 0.22);

      vec3 vortexField = mix(vDeep, vLush, smoothstep(0.12, 0.52, silkFlow));
      vortexField = mix(vortexField, vBright, smoothstep(0.48, 0.82, silkFlow));
      vortexField = mix(vortexField, vLime, smoothstep(0.80, 1.10, silkFlow) * 0.62);

      float outerFilaments = spow(0.5 + 0.5 * cos(logR * 18.0 - angVortex * 1.0 + sw3 * 3.2), 4.0)
                           * smoothstep(0.32, 1.15, rVortex);
      vortexField += vec3(0.38, 0.94, 0.20) * outerFilaments * 0.34;

      float eyeEnv = exp(-rVortex * rVortex * 2.8);
      float eyeRings = 0.5 + 0.5 * sin(rVortex * 24.0 - angVortex * 2.0 - time * 0.9 + sw3 * 2.4);
      vec3 eyeOpal = motherOfPearlPalette(rVortex * 1.45 + sw3 * 0.95 + 0.18, epsilonChroma);
      vec3 eyeSoft = mix(vec3(0.26, 0.74, 0.62), eyeOpal, 0.56) * (0.74 + 0.26 * eyeRings);
      vortexField = mix(vortexField, eyeSoft, eyeEnv * 0.76);

      float opalStream = exp(-sq((rVortex - 0.52) / 0.22)) * spow(sw1 * sw3, 1.5);
      vortexField += mix(vec3(0.22, 0.90, 0.76), vec3(0.95, 0.82, 0.32), sw2) * opalStream * 0.32;

      cathedral = mix(cathedral, vortexField, vortexSoft);
    }

    float degBoost = 1.0 + 0.42 * smoothstep(0.28, 0.88, degeneracy);
    vec3 witnessField = cathedral * mWitness * degBoost;

    float corePresence = solidCrystal * (1.0 - smoothstep(0.12, 0.72, absVortex));
    vec3 coreLuminous = crystalColor * (1.04 + 0.08 * mWitness);
    col = mix(witnessField, coreLuminous, corePresence);
    col += vec3(0.32, 0.96, 0.30) * wingHalo * (1.0 - corePresence) * mWitness * (1.0 - vortexSoft) * 0.38;
  }

  if (mRibbon > 0.005) {
    vec2 rv = dv0;
    float rGain = clamp(mRibbon, 0.0, 1.4);

    vec4 arc1 = evalCinemaRibbon(rv, 0.72, 0.66,  0.22 + time * 0.04, 0.048, -0.30 + time * 0.06, 2.40, 0.00, 1.00, 1.0);
    vec4 arc2 = evalCinemaRibbon(rv, 0.50, 0.46, -0.32 - time * 0.04, 0.028,  2.15 - time * 0.05, 1.95, 0.56, 1.00, 0.9);
    vec4 arc3 = evalCinemaRibbon(rv, 1.18, 1.02,  0.12 + time * 0.03, 0.042, -1.45 + time * 0.04, 2.25, 0.92, 1.00, 1.1);
    vec4 arc4 = evalCinemaRibbon(rv, 0.92, 0.82, -0.24 + time * 0.03, 0.024,  0.75 - time * 0.04, 1.65, 0.14, 1.00, 1.0);
    vec4 arc5 = evalCinemaRibbon(rv, 0.30, 0.29,  0.52 + time * 0.05, 0.017, -2.10 + time * 0.06, 1.85, 0.36, 1.00, 0.7);

    vec3 ribColor = arc1.rgb + arc2.rgb * 0.88 + arc3.rgb * 0.92 + arc4.rgb * 0.76 + arc5.rgb * 0.68;
    float ribAlpha = clamp(max(max(arc1.a, arc2.a), max(max(arc3.a, arc4.a), arc5.a)) * rGain, 0.0, 0.92);

    col = mix(col, ribColor, ribAlpha * 0.78) + ribColor * rGain * 0.22;

    if (absVortex > 0.25) {
      vec2 focalPt = vortexCenter + vec2(0.08, -0.34);
      float dDot = length(p0 - focalPt);
      float dotCore = exp(-dDot * dDot * 2200.0);
      float dotGlow = exp(-dDot * 24.0) * 0.28;
      col += vec3(0.92, 0.99, 0.96) * (dotCore * 0.85 + dotGlow) * smoothstep(0.25, 0.75, absVortex);
    }
  }

  if (mLattice > 0.005 && mWitness < 0.01) {
    float r = length(p);
    float ring = smoothstep(0.986, 0.998, cos(log(max(r, 0.04)) * 8.0)) * exp(-0.65 * r * r);
    col += vec3(0.22, 0.84, 0.96) * ring * mLattice * 0.07 * solidCrystal;
  }

  col = max(col, vec3(0.0));
  col = col / (1.0 + col * 0.14);
  return clamp(col, 0.0, 1.0);
}

void main() {
  vec2 localPx = gl_FragCoord.xy - u_tile.xy;
  vec2 uv = localPx / max(u_tile.zw, vec2(1.0));
  float aspect = u_tile.z / max(u_tile.w, 1.0);

  vec2 p0 = (uv - 0.5) * vec2(aspect, 1.0) * (2.15 / max(u_zoom, 0.25)) + u_pan;

  float mFold    = u_mod_enable[0] * u_mod_weight[0];
  float mCga     = u_mod_enable[1] * u_mod_weight[1];
  float mChroma  = u_mod_enable[2] * u_mod_weight[2];
  float mCD      = u_mod_enable[3] * u_mod_weight[3];
  float mHorn    = u_mod_enable[5] * u_mod_weight[5];
  float mJoyal   = u_mod_enable[7] * u_mod_weight[7];
  float mWitness = u_mod_enable[8] * u_mod_weight[8];

  vec4 blades = vec4(
    clamp(0.5 * (u_cga_grades[0] + u_cga_grades[1]), 0.0, 1.0),
    clamp(u_cga_grades[2], 0.0, 1.0),
    clamp(u_cga_grades[3], 0.0, 1.0),
    clamp(0.5 * (u_cga_grades[4] + u_cga_grades[5]), 0.0, 1.0)
  );

  vec2 seedMapped = vec2(-0.24 + u_seed.x * 1.15, 0.45 + u_seed.y * 1.10);
  float mOrbit = clamp(0.45 + 0.55 * max(mFold, mCga), 0.0, 1.0);
  float witnessAmt = mWitness * u_witness_gain;
  float ribbonAmt = u_ribbon_gain * (0.25 + 0.75 * mWitness);

  vec3 col = evaluateSatoriCore(
    p0,
    u_time,
    seedMapped,
    u_julia_mix,
    u_base_flow_angle,
    u_master_chroma,
    u_epsilon_chroma,
    blades,
    clamp(u_degeneracy, 0.0, 0.98),
    u_striation_freq,
    u_horn_sharpness * (0.65 + 0.35 * mHorn),
    mOrbit,
    clamp(mFold, 0.0, 1.2),
    clamp(mCD, 0.0, 1.2),
    clamp(mChroma, 0.0, 1.2),
    witnessAmt,
    ribbonAmt,
    mJoyal,
    u_vortex_strength,
    u_vortex_center
  );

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
