import { bindings, defineConfig, defineWorker } from "cf/config";

// PRIVATE PREVIEW of the biology section (branch preview/biology only; never merge this file into main).
// A separate Worker, lts-bio-preview, on its workers.dev address only: no custom domain, no route, and none of the
// production bindings (its own D1 catalogue lts-bio-preview; no desk KV, no submissions database, no desk secrets, so
// the desk is offline and nothing is written to production services). Every request needs the PREVIEW_PASSWORD secret
// (HTTP Basic auth, worker/entry.ts), set with the secrets API, never in this file.
// Deployed by .github/workflows/deploy-bio-preview.yml, which refuses a build whose config names anything else.
export default defineConfig({
  worker: defineWorker({
    name: "lts-bio-preview",
    entrypoint: "./worker/entry.ts",
    compatibilityDate: "2026-11-10",
    workersDev: true,
    previewUrls: false,
    observability: { enabled: true, headSamplingRate: 0.01 },
    assets: {
      htmlHandling: "none",
      notFoundHandling: "none",
      // Every request goes through the Worker (the password gate), static files included.
      runWorkerFirst: true,
    },
    env: {
      ASSETS: bindings.assets(),
      NEXT_PUBLIC_SITE_URL: bindings.text("https://lts-bio-preview.openmathagents.workers.dev"),
      NEXT_PUBLIC_SUPPORT_URL: bindings.text("https://ko-fi.com/guillaumebaud"),
      NEXT_PUBLIC_SPONSOR_URL: bindings.text("https://ko-fi.com/guillaumebaud"),
      CATALOG: bindings.d1({ id: "f69f1f14-12b4-45ca-9697-3b7578846ba8", name: "lts-bio-preview" }),
    },
  }),
});
