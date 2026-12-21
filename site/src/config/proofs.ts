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
}

const corpus = generatedProofs as ProofCorpus

export const siteConfig: SiteConfig = {
  name: 'Hanzo AI',
  fullName: 'Hanzo AI Research',
  description:
    'Machine-checked Lean 4 formal verification suite for Hanzo protocols, cryptographic transports, blind egress custody, atomic credit ledgers, HA consensus, memory banks, orthogonal projection, and AI compute markets.',
  website: 'https://hanzo.ai',
  github: 'https://github.com/hanzoai',
  proofsRepo: corpus.repository,
  papersUrl: 'https://papers.hanzo.ai',
  hipsUrl: 'https://hips.hanzo.ai',
  zooProofsUrl: 'https://proofs.zoo.ngo',
  luxProofsUrl: 'https://proofs.lux.network',
  corpus,
}

export function hipUrl(hip: string): string {
  const num = hip.replace(/^HIP-0*/i, '')
  return `https://hips.hanzo.ai/hip-${num.padStart(4, '0')}`
}
