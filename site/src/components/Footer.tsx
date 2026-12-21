import type { SiteConfig } from '@/config/proofs'

interface FooterProps {
  config: SiteConfig
}

export function Footer({ config }: FooterProps) {
  return (
    <footer className="border-t border-border/60 mt-20">
      <div className="max-w-7xl mx-auto px-6 py-8">
        <div className="flex flex-col md:flex-row items-center justify-between gap-4">
          <div className="flex flex-col sm:flex-row items-center gap-2 sm:gap-4 text-sm text-muted-foreground">
            <span>&copy; {new Date().getFullYear()} {config.fullName}</span>
            <span className="hidden sm:inline">·</span>
            <span className="font-mono text-xs">
              Lean {config.corpus.leanVersion} · 0 sorry · 0 custom axioms
            </span>
          </div>
          <div className="flex flex-wrap items-center justify-center gap-5 text-sm">
            <a
              href={config.papersUrl}
              target="_blank"
              rel="noopener noreferrer"
              className="text-muted-foreground hover:text-foreground transition-colors"
            >
              Papers
            </a>
            <a
              href={config.hipsUrl}
              target="_blank"
              rel="noopener noreferrer"
              className="text-muted-foreground hover:text-foreground transition-colors"
            >
              HIPs
            </a>
            <a
              href={config.zooProofsUrl}
              target="_blank"
              rel="noopener noreferrer"
              className="text-muted-foreground hover:text-foreground transition-colors"
            >
              proofs.zoo.ngo
            </a>
            <a
              href={config.luxProofsUrl}
              target="_blank"
              rel="noopener noreferrer"
              className="text-muted-foreground hover:text-foreground transition-colors"
            >
              proofs.lux.network
            </a>
            <a
              href="/proofs.json"
              className="font-mono text-xs text-muted-foreground hover:text-foreground transition-colors"
            >
              proofs.json
            </a>
            <a
              href="/llms.txt"
              className="font-mono text-xs text-muted-foreground hover:text-foreground transition-colors"
            >
              llms.txt
            </a>
            <a
              href={config.proofsRepo}
              target="_blank"
              rel="noopener noreferrer"
              className="text-muted-foreground hover:text-foreground transition-colors"
            >
              GitHub
            </a>
          </div>
        </div>
      </div>
    </footer>
  )
}
