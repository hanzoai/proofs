import Lake
open Lake DSL

package hanzoFormal where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

-- Every library is a default target, so `lake build` builds the whole corpus.
-- Pure Lean 4.14.0 with zero external dependencies for deterministic,
-- offline-reproducible machine checking against the minimal Lean kernel.

@[default_target]
lean_lib Hanzo where
  srcDir := "."
  roots := #[
    `Hanzo.ZapTransport,
    `Hanzo.CredentialIsolation,
    `Hanzo.AtomicBillingLedger,
    `Hanzo.QuasarKineHA,
    `Hanzo.HmemMemoryBank,
    `Hanzo.NullSpaceOrthogonality,
    `Hanzo.HamiltonianMarketMaker,
    `Hanzo.PouiIncentives,
    `Hanzo.McpCodeMode
  ]

@[default_target]
lean_lib Agent where
  srcDir := "."
  roots := #[
    `Agent.Safety,
    `Agent.MCP,
    `Agent.Delegation,
    `Agent.Workflow,
    `Agent.Identity,
    `Agent.Memory,
    `Agent.GRPO,
    `Agent.Consensus,
    `Agent.SelfImprovement
  ]

@[default_target]
lean_lib ML where
  srcDir := "."
  roots := #[
    `ML.CandleTensor,
    `ML.JinPipeline
  ]

@[default_target]
lean_lib Gateway where
  srcDir := "."
  roots := #[
    `Gateway.Auth,
    `Gateway.RateLimit,
    `Gateway.Routing
  ]

@[default_target]
lean_lib Platform where
  srcDir := "."
  roots := #[
    `Platform.Deploy,
    `Platform.SBOM,
    `Platform.Monitoring,
    `Platform.Harness,
    `Platform.HAGrid
  ]

@[default_target]
lean_lib KMS where
  srcDir := "."
  roots := #[
    `KMS.Secrets
  ]

@[default_target]
lean_lib Compute where
  srcDir := "."
  roots := #[
    `Compute.PoAI,
    `Compute.PoAIUsefulWork,
    `Compute.ConfidentialCompute,
    `Compute.Swarm,
    `Compute.Billing
  ]

@[default_target]
lean_lib CRDT where
  srcDir := "."
  roots := #[
    `CRDT.Privacy,
    `CRDT.Commutativity,
    `CRDT.Anchor
  ]

@[default_target]
lean_lib Satori where
  srcDir := "."
  roots := #[
    `Satori.WitnessEncoding,
    `Satori.CayleyDickson,
    `Satori.HornDescent,
    `Satori.NetworkEvolution,
    `Satori.CategoryTopology,
    `Satori.HypergeometricCSG,
    `Satori.ArtificialSociety,
    `Satori.CertifiedEvolution,
    `Satori.RuntimeSimulation,
    `Satori.WitnessCapacity,
    `Satori.Measurement,
    `Satori.WitnessAlgebra,
    `Satori.HopfSymbolicDynamics,
    `Satori.Admission,
    `Satori.Simulation,
    `Satori.Relation,
    `Satori.Capacity,
    `Satori.Search,
    `Satori.Margin,
    `Satori.Covering,
    `Satori.Closure,
    `Satori.Nerve,
    `Satori.Gluing,
    `Satori.Phase,
    `Satori.Region,
    `Satori.Scalar,
    `Satori.Attain,
    `Satori.Signature,
    `Satori.Tower,
    `Satori.Promotion,
    `Satori.Budget,
    `Satori.Merge,
    `Satori.Conformal,
    `Satori.Width,
    `Satori.Filler,
    `Satori.Packet,
    `Satori.Migration,
    `Satori.Rotation
  ]
