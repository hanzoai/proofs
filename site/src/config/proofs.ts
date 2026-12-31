import generatedProofs from '@/generated/proofs.json'

export type ProofTool = 'lean4'
export type ProofStatus = 'proved'

export interface TheoremEntry {
  name: string
  qualifiedName: string
  kind: string
  line: number
  sourceUrl: string
}

export interface ProofModule {
  id: string
  moduleName: string
  namespace: string
  relativePath: string
  title: string
  subtitle: string
  category: string
  abstract: string
  tool: ProofTool
  status: ProofStatus
  hips: string[]
  tags: string[]
  theoremCount: number
  helperLemmaCount: number
  totalCheckedCount: number
  linesOfCode: number
  theorems: TheoremEntry[]
  sourceUrl: string
  githubUrl: string
}

export interface CategorySummary {
  name: string
  moduleCount: number
  theoremCount: number
}

export interface ProofCorpus {
  schemaVersion: string
  project: string
  siteUrl: string
  repository: string
  leanToolchain: string
  leanVersion: string
  zeroSorry: boolean
  zeroAdmit: boolean
  zeroCustomAxioms: boolean
  kernelAxiomsOnly: string[]
  totalModules: number
  totalTheorems: number
  totalCheckedDeclarations: number
  categories: CategorySummary[]
  modules: ProofModule[]
}

export interface SatoriSuiteConfig {
  title: string
  subtitle: string
  leanVersion: string
  leanModules: number
  leanTheorems: number
  z3Version: string
  z3Files: number
  z3Obligations: number
  agdaModules: number
  graphNodes: number
  zipSpecs: string[]
  hipSpecs: string[]
  specs: string[]
  graphUrl: string
  satoriDirUrl: string
  witnessPath: string
}

export interface SiteConfig {
  name: string
  fullName: string
  description: string
  website: string
  github: string
  proofsRepo: string
  papersUrl: string
  hipsUrl: string
  zooProofsUrl: string
  luxProofsUrl: string
  corpus: ProofCorpus
  satoriSuite: SatoriSuiteConfig
}

const corpus = generatedProofs as ProofCorpus

export const siteConfig: SiteConfig = {
  name: 'Hanzo AI',
  fullName: 'Hanzo AI Research',
  description:
    'Machine-checked Lean 4 formal verification suite for Hanzo protocols, Satori Cayley-Dickson & Cl(4,1) witness encoding, cryptographic transports, blind egress custody, atomic credit ledgers, HA consensus, memory banks, orthogonal projection, and AI compute markets.',
  website: 'https://hanzo.ai',
  github: 'https://github.com/hanzoai',
  proofsRepo: corpus.repository,
  papersUrl: 'https://papers.hanzo.ai',
  hipsUrl: 'https://hips.hanzo.ai',
  zooProofsUrl: 'https://proofs.zoo.ngo',
  luxProofsUrl: 'https://proofs.lux.network',
  corpus,
  satoriSuite: {
    title: 'Satori Formal Verification Suite',
    subtitle:
      'Level III certified evolutionary category I_safe, root kernel K0 verifier refinement, 4-state horn filling, witnessed epistemic memory promotion, meta-topos optometry lens gluing, Cayley-Dickson zero-divisor obstructions, Cl(4,1) Witt null cones and conformal CSG signed distance fields, witness-augmented retraction D(E(x), W(x)) = x, simplicial 2-horn sheaf descent, epistemic lenses & artificial society, stratified symbolic packets, and natural-transformation substrate evolution.',
    leanVersion: '4.14.0',
    leanModules: 8,
    leanTheorems: 82,
    z3Version: '5.5.0',
    z3Files: 10,
    z3Obligations: 48,
    agdaModules: 3,
    graphNodes: 100,
    zipSpecs: [
      'ZIP-0903',
      'ZIP-0904',
      'ZIP-0905',
      'ZIP-0906',
      'ZIP-0907',
      'ZIP-0908',
      'ZIP-0909',
    ],
    hipSpecs: ['HIP-1518', 'HIP-1519', 'HIP-1520', 'HIP-1521'],
    specs: [
      'ZIP-0903',
      'ZIP-0904',
      'ZIP-0905',
      'ZIP-0906',
      'ZIP-0907',
      'ZIP-0908',
      'ZIP-0909',
      'HIP-1518',
      'HIP-1519',
      'HIP-1520',
      'HIP-1521',
    ],
    graphUrl: `${corpus.repository}/blob/main/graph/dependency-graph.json`,
    satoriDirUrl: `${corpus.repository}/tree/main/satori`,
    witnessPath: '/witness',
  },
}

export function hipUrl(spec: string): string {
  if (/^ZIP-/i.test(spec)) {
    const num = spec.replace(/^ZIP-0*/i, '')
    return `https://zips.zoo.ngo/zip-${num.padStart(4, '0')}`
  }
  const num = spec.replace(/^HIP-0*/i, '')
  return `https://hips.hanzo.ai/hip-${num.padStart(4, '0')}`
}
