import type { Metadata } from 'next'
import { ExternalLink, ShieldCheck, Sparkles } from 'lucide-react'
import { hipUrl, siteConfig } from '@/config/proofs'
import { Header } from '@/components/Header'
import { Footer } from '@/components/Footer'
import { SatoriWitnessExplorer } from '@/components/SatoriWitnessExplorer'

export const metadata: Metadata = {
  title: `Satori Witness Explorer — ${siteConfig.name} Formal Proofs`,
  description:
    'Interactive 60fps WebGL2 Cayley-Dickson & Conformal Geometric Algebra Cl(4,1) Witness Visualizer for Zen 1–8, Kai, Enso, Sekai, Jin, and Hanzo Creative Suite.',
}

export default function WitnessPage() {
  const { corpus, satoriSuite } = siteConfig

  return (
    <div className="min-h-svh flex flex-col bg-background">
      <Header config={siteConfig} />

      <main className="flex-1 max-w-[1600px] w-full mx-auto px-4 sm:px-6 pt-5 pb-10">
        <div className="flex flex-col lg:flex-row lg:items-center justify-between gap-3 mb-4">
          <div>
            <div className="inline-flex flex-wrap items-center gap-2 px-2.5 py-1 rounded-md border border-border bg-card text-[11px] font-mono text-muted-foreground mb-2">
              <Sparkles className="h-3.5 w-3.5 text-emerald-400" />
              <span className="text-foreground font-semibold">Satori Witness Visualizer</span>
              <span>·</span>
              <span>
                {satoriSuite.leanTheorems} zero-axiom Lean {satoriSuite.leanVersion} theorems (
                {corpus.totalTheorems} corpus)
              </span>
              <span>·</span>
              <span>
                {satoriSuite.z3Obligations} Z3 {satoriSuite.z3Version} obligations (
                {satoriSuite.z3Files} files)
              </span>
              <span>·</span>
              <span>{satoriSuite.agdaModules} Cubical Agda modules</span>
              <span>·</span>
              <span>{satoriSuite.graphNodes}-node Dependency Graph</span>
            </div>
            <h1 className="text-xl sm:text-2xl font-bold tracking-tight">
              Level III Certified Evolution, Cayley–Dickson &amp; Cl(4,1) Witness Explorer
            </h1>
          </div>

          <div className="flex flex-wrap items-center gap-1.5 text-xs font-mono">
            {satoriSuite.zipSpecs.map((spec) => (
              <a
                key={spec}
                href={hipUrl(spec)}
                target="_blank"
                rel="noopener noreferrer"
                title="Open Mathematical Primitive (Zoo Improvement Proposal)"
                className="inline-flex items-center gap-1 px-2 py-1 rounded border border-emerald-500/35 bg-emerald-500/10 text-emerald-300 hover:border-emerald-400 transition-colors"
              >
                {spec}
                <ExternalLink className="h-2.5 w-2.5" />
              </a>
            ))}
            {satoriSuite.hipSpecs.map((spec) => (
              <a
                key={spec}
                href={hipUrl(spec)}
                target="_blank"
                rel="noopener noreferrer"
                title="Hanzo ML & Cloud Verification Infrastructure (HIP)"
                className="inline-flex items-center gap-1 px-2 py-1 rounded border border-cyan-500/35 bg-cyan-500/10 text-cyan-300 hover:border-cyan-400 transition-colors"
              >
                {spec}
                <ExternalLink className="h-2.5 w-2.5" />
              </a>
            ))}
            <a
              href={satoriSuite.graphUrl}
              target="_blank"
              rel="noopener noreferrer"
              className="inline-flex items-center gap-1 px-2.5 py-1 rounded border border-border bg-card text-muted-foreground hover:text-foreground transition-colors"
            >
              <ShieldCheck className="h-3.5 w-3.5" />
              {satoriSuite.graphNodes}-node graph
            </a>
          </div>
        </div>

        <SatoriWitnessExplorer initialPreset={3} initialMode="single" />
      </main>

      <Footer config={siteConfig} />
    </div>
  )
}
