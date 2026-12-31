import { ArrowRight, ExternalLink, FileJson, ShieldCheck, Sparkles, Terminal } from 'lucide-react'
import { hipUrl, siteConfig } from '@/config/proofs'
import { Header } from '@/components/Header'
import { ProofExplorer } from '@/components/ProofExplorer'
import { Footer } from '@/components/Footer'

export default function Home() {
  const { corpus, satoriSuite } = siteConfig

  return (
    <div className="min-h-svh flex flex-col">
      <Header config={siteConfig} />

      <main className="flex-1">
        <section className="max-w-7xl mx-auto px-6 pt-16 pb-12">
          <div className="inline-flex flex-wrap items-center gap-2 px-3 py-1 rounded-md border border-border bg-card text-xs font-mono text-muted-foreground mb-5">
            <ShieldCheck className="h-3.5 w-3.5 text-foreground" />
            <span className="text-foreground font-semibold">
              Lean {corpus.leanVersion}
            </span>
            <span>·</span>
            <span>0 sorry</span>
            <span>·</span>
            <span>0 admit</span>
            <span>·</span>
            <span>0 custom axioms</span>
          </div>

          <h1 className="text-4xl md:text-5xl font-bold tracking-tight mb-4">
            {siteConfig.name}
            <span className="block text-muted-foreground text-2xl md:text-3xl font-normal mt-1">
              Machine-Checked Formal Proofs
            </span>
          </h1>

          <p className="text-base md:text-lg text-muted-foreground max-w-3xl leading-relaxed mb-8">
            {siteConfig.description}
          </p>

          <div className="grid grid-cols-2 sm:grid-cols-4 gap-3 mb-8 max-w-3xl">
            <div className="rounded-lg border border-border/70 bg-card p-4">
              <div className="text-2xl font-bold font-mono text-foreground">
                {corpus.totalModules}
              </div>
              <div className="text-xs font-mono text-muted-foreground mt-0.5">
                Verified Modules
              </div>
            </div>
            <div className="rounded-lg border border-border/70 bg-card p-4">
              <div className="text-2xl font-bold font-mono text-foreground">
                {corpus.totalTheorems}
              </div>
              <div className="text-xs font-mono text-muted-foreground mt-0.5">
                Public Theorems
              </div>
            </div>
            <div className="rounded-lg border border-border/70 bg-card p-4">
              <div className="text-2xl font-bold font-mono text-foreground">
                {corpus.totalCheckedDeclarations}
              </div>
              <div className="text-xs font-mono text-muted-foreground mt-0.5">
                Checked Proofs
              </div>
            </div>
            <div className="rounded-lg border border-border/70 bg-card p-4">
              <div className="text-2xl font-bold font-mono text-foreground">
                0
              </div>
              <div className="text-xs font-mono text-muted-foreground mt-0.5">
                Sorry / Axioms
              </div>
            </div>
          </div>

          <div className="flex flex-wrap items-center gap-3 text-xs font-mono mb-10">
            <a
              href={satoriSuite.witnessPath}
              className="inline-flex items-center gap-1.5 px-3.5 py-2 rounded-md border border-emerald-500/50 bg-emerald-500/15 text-emerald-300 hover:bg-emerald-500/25 transition-colors"
            >
              <Sparkles className="h-3.5 w-3.5" />
              Launch Witness Explorer (WebGL2)
              <ArrowRight className="h-3.5 w-3.5" />
            </a>
            <a
              href="/proofs.json"
              className="inline-flex items-center gap-1.5 px-3 py-2 rounded-md bg-foreground text-background hover:opacity-90 transition-opacity"
            >
              <FileJson className="h-3.5 w-3.5" />
              proofs.json
            </a>
            <a
              href={siteConfig.hipsUrl}
              target="_blank"
              rel="noopener noreferrer"
              className="inline-flex items-center gap-1.5 px-3 py-2 rounded-md border border-border text-foreground hover:border-foreground/50 transition-colors"
            >
              HIP Specifications
            </a>
            <a
              href={siteConfig.papersUrl}
              target="_blank"
              rel="noopener noreferrer"
              className="inline-flex items-center gap-1.5 px-3 py-2 rounded-md border border-border text-foreground hover:border-foreground/50 transition-colors"
            >
              Research Papers
            </a>
            <code className="hidden sm:inline-flex items-center gap-1.5 px-3 py-2 rounded-md border border-border/60 bg-card text-muted-foreground">
              <Terminal className="h-3.5 w-3.5 text-foreground" />
              cd lean &amp;&amp; lake build
            </code>
          </div>

          {/* Satori Formal Verification Suite & Interactive Witness Launcher */}
          <div className="rounded-xl border border-cyan-500/25 bg-gradient-to-br from-card via-card to-emerald-950/20 p-6">
            <div className="flex flex-col lg:flex-row lg:items-center justify-between gap-6">
              <div className="space-y-3 max-w-3xl">
                <div className="inline-flex flex-wrap items-center gap-1.5 text-[11px] font-mono">
                  <span className="px-2 py-0.5 rounded bg-emerald-500/15 border border-emerald-500/40 text-emerald-400 font-semibold">
                    {satoriSuite.title}
                  </span>
                  {satoriSuite.zipSpecs.map((spec) => (
                    <a
                      key={spec}
                      href={hipUrl(spec)}
                      target="_blank"
                      rel="noopener noreferrer"
                      title="Open Mathematical Primitive (Zoo Improvement Proposal)"
                      className="inline-flex items-center gap-1 px-2 py-0.5 rounded border border-emerald-500/30 bg-emerald-500/5 text-emerald-300/90 hover:text-emerald-200 hover:border-emerald-400/60 transition-colors"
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
                      className="inline-flex items-center gap-1 px-2 py-0.5 rounded border border-cyan-500/35 bg-cyan-500/5 text-cyan-300/90 hover:text-cyan-200 hover:border-cyan-400/60 transition-colors"
                    >
                      {spec}
                      <ExternalLink className="h-2.5 w-2.5" />
                    </a>
                  ))}
                </div>

                <h2 className="text-xl sm:text-2xl font-semibold tracking-tight text-foreground">
                  Level III Certified Evolution, Cl(4,1) Hypergeometric CSG &amp; Off-Shell Witness Pullback
                </h2>

                <p className="text-sm text-muted-foreground leading-relaxed">
                  {satoriSuite.subtitle}
                </p>

                <div className="grid grid-cols-2 sm:grid-cols-4 gap-2.5 pt-1">
                  <div className="rounded-md border border-border/70 bg-background/60 px-3 py-2">
                    <div className="text-lg font-bold font-mono text-foreground">
                      {satoriSuite.leanTheorems}
                      <span className="text-xs font-normal text-muted-foreground">
                        /{corpus.totalTheorems}
                      </span>
                    </div>
                    <div className="text-[11px] font-mono text-muted-foreground">
                      Zero-Axiom Lean {satoriSuite.leanVersion} ({satoriSuite.leanModules} mods)
                    </div>
                  </div>
                  <div className="rounded-md border border-border/70 bg-background/60 px-3 py-2">
                    <div className="text-lg font-bold font-mono text-foreground">
                      {satoriSuite.z3Obligations}
                    </div>
                    <div className="text-[11px] font-mono text-muted-foreground">
                      Z3 {satoriSuite.z3Version} Obligations ({satoriSuite.z3Files} files)
                    </div>
                  </div>
                  <div className="rounded-md border border-border/70 bg-background/60 px-3 py-2">
                    <div className="text-lg font-bold font-mono text-foreground">
                      {satoriSuite.agdaModules}
                    </div>
                    <div className="text-[11px] font-mono text-muted-foreground">
                      Cubical Agda Modules
                    </div>
                  </div>
                  <div className="rounded-md border border-border/70 bg-background/60 px-3 py-2">
                    <div className="text-lg font-bold font-mono text-foreground">
                      {satoriSuite.graphNodes}
                    </div>
                    <div className="text-[11px] font-mono text-muted-foreground">
                      Dependency Graph Nodes
                    </div>
                  </div>
                </div>
              </div>

              <div className="flex flex-col sm:flex-row lg:flex-col gap-2.5 shrink-0">
                <a
                  href={satoriSuite.witnessPath}
                  className="inline-flex items-center justify-center gap-2 px-5 py-3 rounded-lg bg-emerald-500 text-black font-mono text-xs font-bold hover:bg-emerald-400 transition-colors shadow-[0_0_24px_rgba(16,185,129,0.28)]"
                >
                  <Sparkles className="h-4 w-4" />
                  Open 60fps Witness Explorer
                  <ArrowRight className="h-4 w-4" />
                </a>
                <a
                  href={satoriSuite.graphUrl}
                  target="_blank"
                  rel="noopener noreferrer"
                  className="inline-flex items-center justify-center gap-1.5 px-4 py-2 rounded-lg border border-border text-xs font-mono text-muted-foreground hover:text-foreground hover:border-foreground/40 transition-colors"
                >
                  Inspect {satoriSuite.graphNodes}-Node Graph JSON
                  <ExternalLink className="h-3.5 w-3.5" />
                </a>
              </div>
            </div>
          </div>
        </section>

        <ProofExplorer corpus={corpus} />
      </main>

      <Footer config={siteConfig} />
    </div>
  )
}
