import { FileJson, ShieldCheck, Terminal } from 'lucide-react'
import { siteConfig } from '@/config/proofs'
import { Header } from '@/components/Header'
import { ProofExplorer } from '@/components/ProofExplorer'
import { Footer } from '@/components/Footer'

export default function Home() {
  const { corpus } = siteConfig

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

          <div className="flex flex-wrap items-center gap-3 text-xs font-mono">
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
        </section>

        <ProofExplorer corpus={corpus} />
      </main>

      <Footer config={siteConfig} />
    </div>
  )
}
