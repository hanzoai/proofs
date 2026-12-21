'use client'

import { useMemo, useState } from 'react'
import { Search } from 'lucide-react'
import type { ProofCorpus } from '@/config/proofs'
import { ProofCard } from './ProofCard'

interface ProofExplorerProps {
  corpus: ProofCorpus
}

export function ProofExplorer({ corpus }: ProofExplorerProps) {
  const [selectedCategory, setSelectedCategory] = useState<string>('All')
  const [query, setQuery] = useState('')

  const filtered = useMemo(() => {
    const q = query.trim().toLowerCase()
    return corpus.modules.filter((m) => {
      if (selectedCategory !== 'All' && m.category !== selectedCategory) {
        return false
      }
      if (!q) return true
      const haystack = [
        m.title,
        m.subtitle,
        m.moduleName,
        m.abstract,
        ...m.hips,
        ...m.tags,
        ...m.theorems.map((t) => t.name),
      ]
        .join(' ')
        .toLowerCase()
      return haystack.includes(q)
    })
  }, [corpus.modules, selectedCategory, query])

  return (
    <div className="max-w-7xl mx-auto px-6 pb-20">
      <div className="flex flex-col lg:flex-row lg:items-center justify-between gap-4 pb-8 border-b border-border/60 mb-8">
        <div className="flex flex-wrap gap-2">
          <button
            type="button"
            onClick={() => setSelectedCategory('All')}
            className={`px-3 py-1.5 text-xs font-mono rounded-md border transition-colors ${
              selectedCategory === 'All'
                ? 'bg-foreground text-background border-foreground'
                : 'border-border text-muted-foreground hover:text-foreground hover:border-foreground/40'
            }`}
          >
            All ({corpus.totalModules})
          </button>
          {corpus.categories.map((cat) => (
            <button
              key={cat.name}
              type="button"
              onClick={() => setSelectedCategory(cat.name)}
              className={`px-3 py-1.5 text-xs font-mono rounded-md border transition-colors ${
                selectedCategory === cat.name
                  ? 'bg-foreground text-background border-foreground'
                  : 'border-border text-muted-foreground hover:text-foreground hover:border-foreground/40'
              }`}
            >
              {cat.name} ({cat.moduleCount})
            </button>
          ))}
        </div>

        <div className="relative w-full lg:w-72">
          <Search className="h-3.5 w-3.5 text-muted-foreground absolute left-3 top-1/2 -translate-y-1/2 pointer-events-none" />
          <input
            type="search"
            value={query}
            onChange={(e) => setQuery(e.target.value)}
            placeholder="Filter modules, HIPs, or theorems..."
            aria-label="Filter proof modules"
            className="w-full pl-9 pr-3 py-1.5 text-xs font-mono bg-background border border-border rounded-md text-foreground placeholder:text-muted-foreground focus:outline-none focus:border-foreground"
          />
        </div>
      </div>

      {filtered.length > 0 ? (
        <div className="grid gap-4 sm:grid-cols-2 lg:grid-cols-3">
          {filtered.map((proof) => (
            <ProofCard
              key={proof.id}
              proof={proof}
              leanVersion={corpus.leanVersion}
            />
          ))}
        </div>
      ) : (
        <div className="text-center py-20 border border-border/60 rounded-lg">
          <p className="text-sm font-mono text-muted-foreground">
            No proof modules matched &ldquo;{query}&rdquo;.
          </p>
        </div>
      )}
    </div>
  )
}
