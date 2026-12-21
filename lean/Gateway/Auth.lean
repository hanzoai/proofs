/-
  Gateway Auth Correctness (HIP-0026)

  Models the Hanzo API gateway authentication and scope enforcement check.
  Unauthorized or under-scoped requests cannot access protected resources.

  Maps to:
  - hanzo/gateway: unified auth forwarding
  - hanzo/iam: OAuth 2.1 / OIDC identity & scope claims
-/

namespace Gateway.Auth

/-- Auth result -/
inductive AuthResult where
  | authorized (scopes : List String)
  | unauthorized (reason : String)
  deriving DecidableEq, Repr

/-- A request with identity context -/
structure Request where
  token : Option Nat    -- OIDC token (None = anonymous)
  path : String
  method : String
  deriving DecidableEq, Repr

/-- Route protection level -/
inductive Protection where
  | public_                          -- No auth required
  | authenticated                    -- Any valid token
  | scoped (required : List String)  -- Specific OAuth scopes needed
  deriving DecidableEq, Repr

/-- Pluggable token verification function (provided by IAM/OIDC verifier). -/
abbrev TokenVerifier := Nat → AuthResult

/-- Check whether every required scope is granted by the token's scope list. -/
def hasAllScopes (granted required : List String) : Bool :=
  required.all (fun s => granted.contains s)

/-- Check if a request is authorized for a route under verifier `verify`. -/
def checkAuth (verify : TokenVerifier) (req : Request) (prot : Protection) : AuthResult :=
  match prot with
  | .public_ => .authorized []
  | .authenticated =>
    match req.token with
    | none => .unauthorized "No token provided"
    | some t => verify t
  | .scoped required =>
    match req.token with
    | none => .unauthorized "No token provided"
    | some t =>
      match verify t with
      | .unauthorized reason => .unauthorized reason
      | .authorized granted =>
        if hasAllScopes granted required then .authorized granted
        else .unauthorized "Insufficient scope"

/-- Public routes always authorize -/
theorem public_always_authorized (verify : TokenVerifier) (req : Request) :
    checkAuth verify req .public_ = .authorized [] := rfl

/-- No token ⟹ unauthorized for authenticated routes -/
theorem no_token_unauthorized (verify : TokenVerifier) (req : Request)
    (h : req.token = none) :
    checkAuth verify req .authenticated = .unauthorized "No token provided" := by
  simp [checkAuth, h]

/-- No token ⟹ unauthorized for scoped routes -/
theorem no_token_unauthorized_scoped (verify : TokenVerifier) (req : Request)
    (scopes : List String) (h : req.token = none) :
    checkAuth verify req (.scoped scopes) = .unauthorized "No token provided" := by
  simp [checkAuth, h]

/-- Invalid token always fails scoped routes -/
theorem invalid_token_denied_scoped (verify : TokenVerifier) (req : Request)
    (t : Nat) (reason : String) (required : List String)
    (ht : req.token = some t) (hv : verify t = .unauthorized reason) :
    checkAuth verify req (.scoped required) = .unauthorized reason := by
  simp [checkAuth, ht, hv]

/-- Missing required scope denies access even for a valid OIDC token -/
theorem missing_scope_denied (verify : TokenVerifier) (req : Request)
    (t : Nat) (granted required : List String) (s : String)
    (ht : req.token = some t)
    (hv : verify t = .authorized granted)
    (hs_req : s ∈ required)
    (hs_not : granted.contains s = false) :
    checkAuth verify req (.scoped required) = .unauthorized "Insufficient scope" := by
  have hfalse : hasAllScopes granted required = false := by
    unfold hasAllScopes
    cases h : required.all (fun x => granted.contains x)
    · rfl
    · have hmem := List.all_eq_true.mp h s hs_req
      rw [hs_not] at hmem
      cases hmem
  simp [checkAuth, ht, hv, hfalse]

/-- Authorized scoped access implies every required scope is held by the token -/
theorem scoped_auth_guarantees_scopes (verify : TokenVerifier) (req : Request)
    (required granted : List String)
    (h : checkAuth verify req (.scoped required) = .authorized granted) :
    ∀ s ∈ required, granted.contains s = true := by
  unfold checkAuth at h
  cases htok : req.token with
  | none => simp [htok] at h
  | some t =>
    simp [htok] at h
    cases hv : verify t with
    | unauthorized r => simp [hv] at h
    | authorized gs =>
      simp [hv] at h
      split at h
      · rename_i hscopes
        cases h
        intro s hs
        exact List.all_eq_true.mp hscopes s hs
      · cases h

end Gateway.Auth
