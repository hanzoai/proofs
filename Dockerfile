# proofs.hanzo.ai — the machine-checked-proof index, served by the Hanzo native
# static server. Two stages, one image, no runtime Node.
#
#   1. build — npm ci + prebuild (parses lean/ into public/proofs.json,
#              sitemap.xml, llms.txt) + next build (output:'export').
#   2. serve — ghcr.io/hanzoai/static (scratch + one Go binary) on :3000.

FROM node:22-slim AS build
WORKDIR /app/site
COPY site/package.json site/package-lock.json ./
RUN npm ci
COPY lean/ /app/lean/
COPY site/ ./
ENV NODE_OPTIONS=--max-old-space-size=4096
RUN npm run build

FROM ghcr.io/hanzoai/static:0.5.15
COPY --from=build /app/site/out /public
