'use client'

import { useState } from 'react'
import { Check, ChevronDown, ChevronRight, Code2, ExternalLink, ShieldCheck } from 'lucide-react'
import { hipUrl, type ProofModule } from '@/config/proofs'

interface ProofCardProps {
  proof: ProofModule
  leanVersion: string
}

export function ProofCard({ proof, leanVersion }: ProofCardProps) {
  const [expanded, setExpanded] = useState(false)

  return (
    <article className="group flex flex-col rounded-lg border border-border/70 bg-card hover:border-foreground/40 transition-colors">
      <div className="p-5 flex-1 flex flex-col">
        <div className="flex items-center justify-between gap-2 mb-3">
          <div className="flex flex-wrap items-center gap-1.5">
            <span className="px-2 py-0.5 text-[11px] font-mono border border-border bg-accent text-foreground rounded">
              Lean {leanVersion}
            </span>
            <span className="inline-flex items-center gap-1 px-2 py-0.5 text-[11px] font-mono bg-foreground text-background rounded">
              <Check className="h-3 w-3" />
              Proved
            </span>
          </div>
          <span className="text-[11px] font-mono text-muted-foreground">
            {proof.category}
          </span>
        </div>

        <h2 className="text-base font-semibold mb-1 text-foreground leading-snug">
          {proof.title}
        </h2>

        <h3 className="text-xs font-mono text-muted-foreground mb-3">
          {proof.moduleName}
        </h3>

        <p className="text-sm text-muted-foreground mb-4 leading-relaxed flex-1">
          {proof.abstract}
        </p>

        {proof.hips.length > 0 && (
          <div className="flex flex-wrap gap-1.5 mb-3">
            {proof.hips.map((hip) => (
              <a
                key={hip}
                href={hipUrl(hip)}
                target="_blank"
                rel="noopener noreferrer"
                className="inline-flex items-center gap-1 px-2 py-0.5 text-[11px] font-mono border border-border rounded text-foreground hover:bg-foreground hover:text-background transition-colors"
              >
                {hip}
                <ExternalLink className="h-2.5 w-2.5" />
              </a>
            ))}
          </div>
        )}

        <div className="flex flex-wrap gap-1.5 mb-4">
          {proof.tags.slice(0, 4).map((tag) => (
            <span
              key={tag}
              className="px-2 py-0.5 text-[11px] font-mono bg-accent text-muted-foreground rounded"
            >
              {tag}
            </span>
          ))}
        </div>

        <div className="border-t border-border/50 pt-3 mb-3">
          <button
            type="button"
            onClick={() => setExpanded((prev) => !prev)}
            className="w-full flex items-center justify-between text-xs font-mono text-muted-foreground hover:text-foreground transition-colors"
            aria-expanded={expanded}
          >
            <span className="inline-flex items-center gap-1.5">
              {expanded ? (
                <ChevronDown className="h-3.5 w-3.5" />
              ) : (
                <ChevronRight className="h-3.5 w-3.5" />
              )}
              <span>
                {proof.theoremCount}{' '}
                {proof.theoremCount === 1 ? 'theorem' : 'theorems'}
              </span>
              {proof.helperLemmaCount > 0 && (
                <span className="text-muted-foreground/70">
                  (+{proof.helperLemmaCount} helpers)
                </span>
              )}
            </span>
            <span className="text-[11px] text-muted-foreground/80">
              {proof.linesOfCode} LOC
            </span>
          </button>

          {expanded && (
            <ul className="mt-2.5 space-y-1 max-h-56 overflow-y-auto pr-1">
              {proof.theorems.map((thm) => (
                <li key={thm.name}>
                  <a
                    href={thm.sourceUrl}
                    target="_blank"
                    rel="noopener noreferrer"
                    className="flex items-center justify-between gap-2 px-2 py-1 rounded text-[11px] font-mono text-muted-foreground hover:text-foreground hover:bg-accent transition-colors"
                  >
                    <span className="truncate">{thm.name}</span>
                    <span className="shrink-0 text-[10px] opacity-70">
                      L{thm.line}
                    </span>
                  </a>
                </li>
              ))}
            </ul>
          )}
        </div>

        <div className="flex gap-2">
          <a
            href={proof.sourceUrl}
            target="_blank"
            rel="noopener noreferrer"
            className="flex-1 flex items-center justify-center gap-1.5 px-3 py-1.5 text-xs font-medium bg-foreground text-background rounded-md hover:opacity-90 transition-opacity"
          >
            <Code2 className="h-3.5 w-3.5" />
            View Lean Source
          </a>
          <a
            href={proof.githubUrl}
            target="_blank"
            rel="noopener noreferrer"
            className="px-3 py-1.5 text-xs font-medium border border-border rounded-md text-muted-foreground hover:text-foreground hover:border-foreground/40 transition-colors inline-flex items-center gap-1"
          >
            <ShieldCheck className="h-3.5 w-3.5" />
            Repo
          </a>
        </div>
      </div>
    </article>
  )
}
