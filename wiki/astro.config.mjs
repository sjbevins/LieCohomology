import { defineConfig } from 'astro/config';
import starlight from '@astrojs/starlight';
import react from '@astrojs/react';
import remarkMath from 'remark-math';
import rehypeKatex from 'rehype-katex';

export default defineConfig({
  site: 'https://sjbevins.github.io',
  base: '/LieCohomology',
  markdown: {
    remarkPlugins: [remarkMath],
    rehypePlugins: [rehypeKatex],
  },
  integrations: [
    react(),
    starlight({
      title: 'LieCohomology',
      description:
        'Lean 4 formalization of Chevalley–Eilenberg Lie algebra cohomology, Dixmier & Gysin exact sequences, and Dani–Mainkar nilmanifolds.',
      social: {
        github: 'https://github.com/sjbevins/LieCohomology/tree/ai-formalization',
      },
      customCss: [
        'katex/dist/katex.min.css',
        './src/styles/monograph.css',
      ],
      head: [
        {
          tag: 'meta',
          attrs: {
            name: 'viewport',
            content: 'width=device-width, initial-scale=1, viewport-fit=cover',
          },
        },
        {
          tag: 'meta',
          attrs: {
            name: 'theme-color',
            content: '#FAF8F4',
            media: '(prefers-color-scheme: light)',
          },
        },
        {
          tag: 'meta',
          attrs: {
            name: 'theme-color',
            content: '#0C0F14',
            media: '(prefers-color-scheme: dark)',
          },
        },
        {
          tag: 'link',
          attrs: {
            rel: 'preconnect',
            href: 'https://fonts.googleapis.com',
          },
        },
        {
          tag: 'link',
          attrs: {
            rel: 'preconnect',
            href: 'https://fonts.gstatic.com',
            crossorigin: '',
          },
        },
        {
          tag: 'link',
          attrs: {
            rel: 'stylesheet',
            href: 'https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700&family=JetBrains+Mono:wght@400;500;600&family=Newsreader:ital,opsz,wght@0,6..72,400;0,6..72,500;0,6..72,600;0,6..72,700;1,6..72,400&family=Source+Serif+4:ital,opsz,wght@0,8..60,400;0,8..60,500;0,8..60,600;1,8..60,400&display=swap',
          },
        },
      ],
      sidebar: [
        {
          label: 'Start Here',
          items: [
            { label: 'Overview', slug: 'index' },
            { label: 'Getting Started', slug: 'guide/getting-started' },
            { label: 'Codebase Map & Module DAG', slug: 'guide/codebase-map' },
            { label: 'Conventions & Rosetta Stone', slug: 'guide/conventions' },
            { label: 'Architecture', slug: 'guide/architecture' },
            { label: 'Roadmap & Master Plan', slug: 'guide/roadmap' },
            { label: 'Contributing Lean PRs', slug: 'guide/contributing-lean' },
          ],
        },
        {
          label: 'Literature',
          items: [
            { label: 'Overview & Timeline', slug: 'literature' },
            { label: 'Theorem-to-Lean Index', slug: 'literature/theorem-index' },
            { label: 'Foundational Papers (1954–2000)', slug: 'literature/foundational' },
            { label: 'Dani–Mainkar & Essential', slug: 'literature/dani-mainkar-and-essential' },
            { label: 'Hypergraphs (Aldi–Bevins 2024)', slug: 'literature/hypergraphs-aldi-bevins' },
            { label: 'Path Graphs (arXiv:2611.17014v2)', slug: 'literature/path-graphs-2611-17014' },
            { label: '1954–2026 Audit & Recent', slug: 'literature/recent-2026' },
          ],
        },
        {
          label: 'Examples & Atlas',
          items: [
            { label: 'Overview', slug: 'examples' },
            { label: 'GraphLieDB Gateway', slug: 'examples/cohomology-rings' },
            { label: 'Graph Cohomology Atlas', slug: 'examples/graph-atlas' },
            { label: 'Heisenberg P₂', slug: 'examples/worked-heisenberg-p2' },
            { label: 'Dixmier & Gysin on P₃', slug: 'examples/worked-dixmier-p3' },
            { label: 'Comparing Graph Families', slug: 'examples/comparing-families' },
            { label: 'Kernel Rank Certificates', slug: 'examples/rank-certificates' },
          ],
        },
        {
          label: 'Interactive Lab',
          items: [
            { label: 'Dani–Mainkar Explorer', slug: 'examples/explorer' },
            { label: 'Launch GraphLieDB ↗', link: 'https://sjbevins.github.io/GraphLieDB/', attrs: { target: '_blank', rel: 'noopener noreferrer' } },
          ],
        },
        {
          label: 'Community',
          items: [
            { label: 'Contributions', slug: 'contributions/readme' },
          ],
        },
      ],
      tableOfContents: {
        minHeadingLevel: 2,
        maxHeadingLevel: 3,
      },
      pagination: true,
      lastUpdated: false,
    }),
  ],
});
