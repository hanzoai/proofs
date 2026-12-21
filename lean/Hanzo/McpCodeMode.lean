/-
  MCP Code Mode — Capability Routing & Context Compression (HIP-0010, HIP-0300, HIP-1477)

  Formalizes Hanzo's canonical action-routed MCP tool architecture (19 canonical
  domain tools absorbing 100+ legacy flat tools):
  - Injective collapse & exact roundtrip: every legacy flat tool `(domain, op)`
    maps injectively to canonical `(tool, action)` with exact recovery
  - Authorization equivalence: capability policy evaluation on the flat tool
    surface is strictly equivalent to action-routed authorization on the
    canonical tool surface (zero privilege escalation or loss)
  - Strict schema-token compression bound: whenever flat tool count `N` exceeds
    canonical domain count `K` (`N > K`) and per-tool JSON-schema envelope cost
    exceeds per-action enum cost (`T_tool > T_action`), canonical schema tokens
    are strictly smaller than flat schema tokens (`C_canonical < C_flat`), with
    exact savings `(N - K) * (T_tool - T_action)`
-/

namespace Hanzo.McpCodeMode

/-- Canonical Hanzo MCP tool domains (HIP-0300). -/
inductive CanonicalTool where
  | fs | exec | code | git | fetch | workspace | browser | computer
  | ui | kai | think | plan | memory | tasks | tracker | coding
  | research | skills | hanzo
  deriving DecidableEq, Repr

/-- A legacy flat MCP tool descriptor `(domain, operationName)`. -/
structure FlatTool where
  domain : CanonicalTool
  op : String
  deriving DecidableEq, Repr

/-- A canonical action-routed MCP invocation `(tool, action)`. -/
structure CanonicalCall where
  tool : CanonicalTool
  action : String
  deriving DecidableEq, Repr

/-- Action-routed collapse mapping a legacy flat tool to a canonical `(tool, action)` call. -/
def collapseTool (f : FlatTool) : CanonicalCall :=
  { tool := f.domain, action := f.op }

/-- Inverse expansion reconstructing the legacy flat tool from a canonical call. -/
def expandCall (c : CanonicalCall) : FlatTool :=
  { domain := c.tool, op := c.action }

/-- **Theorem (collapse/expand bijectivity):** `expandCall (collapseTool f) = f`
    and `collapseTool (expandCall c) = c`. -/
theorem collapse_expand_roundtrip (f : FlatTool) :
    expandCall (collapseTool f) = f := rfl

theorem expand_collapse_roundtrip (c : CanonicalCall) :
    collapseTool (expandCall c) = c := rfl

/-- **Theorem (injectivity of canonical tool collapse):** distinct legacy flat
    tools NEVER collide under canonical action routing. -/
theorem collapse_injective (f1 f2 : FlatTool)
    (h : collapseTool f1 = collapseTool f2) :
    f1 = f2 := by
  have h1 := congrArg expandCall h
  exact h1

-- ── Authorization Equivalence Across Tool Collapse ───────────

/-- Flat capability policy granting per-`(domain, op)` permissions. -/
abbrev FlatPolicy := FlatTool → Bool

/-- Canonical action-routed capability policy derived from a flat policy. -/
def liftPolicy (p : FlatPolicy) : CanonicalCall → Bool :=
  fun c => p (expandCall c)

/-- **Theorem (zero-escalation authorization equivalence):**
    A legacy flat tool invocation `f` is authorized under `p` if and only if
    its canonical action-routed call `collapseTool f` is authorized under `liftPolicy p`. -/
theorem auth_equivalence (p : FlatPolicy) (f : FlatTool) :
    liftPolicy p (collapseTool f) = p f := rfl

/-- Scoped domain restriction: denying a canonical domain `d` denies EVERY
    action routed to `d`. -/
def restrictDomain (p : CanonicalCall → Bool) (allowed : CanonicalTool → Bool) :
    CanonicalCall → Bool :=
  fun c => allowed c.tool && p c

theorem restricted_domain_denies_all_actions
    (p : CanonicalCall → Bool) (allowed : CanonicalTool → Bool)
    (c : CanonicalCall) (h : allowed c.tool = false) :
    restrictDomain p allowed c = false := by
  simp [restrictDomain, h]

theorem restricted_domain_refines_policy
    (p : CanonicalCall → Bool) (allowed : CanonicalTool → Bool)
    (c : CanonicalCall) (h : restrictDomain p allowed c = true) :
    p c = true ∧ allowed c.tool = true := by
  have hp := Bool.and_eq_true _ _ |>.mp h
  exact ⟨hp.2, hp.1⟩

-- ── Schema-Token Context Compression Bound (HIP-1477) ────────

/-- Schema token cost model:
    - `N`: number of distinct legacy flat tools
    - `K`: number of canonical domain tools
    - `toolOverhead`: JSON schema wrapper tokens per top-level tool declaration
    - `actionCost`: incremental enum/parameter tokens per action inside a canonical tool -/
def flatSchemaTokens (N toolOverhead : Nat) : Nat :=
  N * toolOverhead

def canonicalSchemaTokens (N K toolOverhead actionCost : Nat) : Nat :=
  K * toolOverhead + (N - K) * actionCost

/-- **Theorem (exact context-token savings identity):**
    Whenever `K ≤ N` and `actionCost ≤ toolOverhead`, canonical action routing
    saves EXACTLY `(N - K) * (toolOverhead - actionCost)` prompt context tokens. -/
theorem exact_schema_token_savings (N K toolOverhead actionCost : Nat)
    (hKN : K ≤ N) (hcost : actionCost ≤ toolOverhead) :
    canonicalSchemaTokens N K toolOverhead actionCost +
      (N - K) * (toolOverhead - actionCost) =
    flatSchemaTokens N toolOverhead := by
  unfold canonicalSchemaTokens flatSchemaTokens
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hcost, ← Nat.add_mul,
      Nat.add_sub_cancel' hKN]

/-- **Theorem (strict context compression bound):**
    Whenever flat tool count strictly exceeds canonical domain count (`N > K`)
    and per-tool envelope overhead exceeds per-action enum cost
    (`toolOverhead > actionCost`), canonical schema tokens are STRICTLY LESS
    than flat schema tokens (`C_canonical < C_flat`). -/
theorem strict_schema_compression (N K toolOverhead actionCost : Nat)
    (hgtN : N > K) (hgtCost : toolOverhead > actionCost) :
    canonicalSchemaTokens N K toolOverhead actionCost <
    flatSchemaTokens N toolOverhead := by
  have hsave := exact_schema_token_savings N K toolOverhead actionCost
    (Nat.le_of_lt hgtN) (Nat.le_of_lt hgtCost)
  have hpos : (N - K) * (toolOverhead - actionCost) > 0 :=
    Nat.mul_pos (by omega) (by omega)
  omega

/-- **Theorem (monotone compression ratio with tool growth):**
    Adding another legacy tool (`N → N + 1`) widens the absolute token savings
    by `toolOverhead - actionCost > 0`. -/
theorem compression_widens_with_scale (N K toolOverhead actionCost : Nat)
    (hKN : K ≤ N) (hgtCost : toolOverhead > actionCost) :
    (flatSchemaTokens (N + 1) toolOverhead - canonicalSchemaTokens (N + 1) K toolOverhead actionCost) >
    (flatSchemaTokens N toolOverhead - canonicalSchemaTokens N K toolOverhead actionCost) := by
  have h1 := exact_schema_token_savings N K toolOverhead actionCost hKN (Nat.le_of_lt hgtCost)
  have h2 := exact_schema_token_savings (N + 1) K toolOverhead actionCost (by omega) (Nat.le_of_lt hgtCost)
  have hsub1 : flatSchemaTokens N toolOverhead - canonicalSchemaTokens N K toolOverhead actionCost =
               (N - K) * (toolOverhead - actionCost) := by omega
  have hsub2 : flatSchemaTokens (N + 1) toolOverhead - canonicalSchemaTokens (N + 1) K toolOverhead actionCost =
               (N + 1 - K) * (toolOverhead - actionCost) := by omega
  rw [hsub1, hsub2]
  have hstep : N + 1 - K = (N - K) + 1 := by omega
  rw [hstep, Nat.add_mul, Nat.one_mul]
  omega

end Hanzo.McpCodeMode
