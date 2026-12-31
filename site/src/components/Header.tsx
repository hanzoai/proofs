'use client'

import { Moon, Sparkles, Sun } from 'lucide-react'
import { useTheme } from 'next-themes'
import type { SiteConfig } from '@/config/proofs'

interface HeaderProps {
  config: SiteConfig
}

export function Header({ config }: HeaderProps) {
  const { theme, setTheme } = useTheme()

  return (
    <header className="border-b border-border/60 bg-background/85 backdrop-blur-sm sticky top-0 z-50">
      <div className="max-w-7xl mx-auto px-6 py-4">
        <div className="flex items-center justify-between gap-4">
          <a href="/" className="flex items-center gap-3 group">
            <Logo />
            <div>
              <span className="block text-base font-semibold tracking-tight leading-tight">
                {config.name}
              </span>
              <span className="block text-xs text-muted-foreground font-mono">
                Formal Proofs
              </span>
            </div>
          </a>

          <div className="flex items-center gap-3 sm:gap-4">
            <a
              href={config.satoriSuite.witnessPath}
              className="inline-flex items-center gap-1.5 px-2.5 py-1 rounded-md border border-emerald-500/40 bg-emerald-500/10 text-xs font-mono text-emerald-400 hover:bg-emerald-500/20 hover:border-emerald-400 transition-colors"
            >
              <Sparkles className="h-3.5 w-3.5" />
              <span>Witness Explorer</span>
            </a>
            <nav className="hidden md:flex items-center gap-5 text-sm">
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
                Zoo Proofs
              </a>
              <a
                href={config.luxProofsUrl}
                target="_blank"
                rel="noopener noreferrer"
                className="text-muted-foreground hover:text-foreground transition-colors"
              >
                Lux Proofs
              </a>
              <a
                href="/proofs.json"
                className="font-mono text-xs text-muted-foreground hover:text-foreground transition-colors"
              >
                proofs.json
              </a>
              <a
                href={config.proofsRepo}
                target="_blank"
                rel="noopener noreferrer"
                className="text-muted-foreground hover:text-foreground transition-colors"
              >
                GitHub
              </a>
            </nav>
            <button
              type="button"
              onClick={() => setTheme(theme === 'dark' ? 'light' : 'dark')}
              className="p-2 rounded-md text-muted-foreground hover:text-foreground hover:bg-accent transition-colors"
              aria-label="Toggle theme"
            >
              <Sun className="h-4 w-4 hidden dark:block" />
              <Moon className="h-4 w-4 block dark:hidden" />
            </button>
          </div>
        </div>
      </div>
    </header>
  )
}

function Logo() {
  return (
    <svg
      viewBox="0 0 67 67"
      className="w-7 h-7 text-foreground"
      fill="currentColor"
      role="img"
      aria-label="Hanzo"
      xmlns="http://www.w3.org/2000/svg"
    >
      <path d="M22.21 67V44.6369H0V67H22.21Z" />
      <path d="M66.7038 22.3184H22.2534L0.0878906 44.6367H44.4634L66.7038 22.3184Z" />
      <path d="M22.21 0H0V22.3184H22.21V0Z" />
      <path d="M66.7198 0H44.5098V22.3184H66.7198V0Z" />
      <path d="M66.7198 67V44.6369H44.5098V67H66.7198Z" />
    </svg>
  )
}
