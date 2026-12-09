import { STATUS_LABEL, VERIFY, type BiologyProblem } from "@/lib/biology-core";
import type { BiologyRow } from "@/components/BiologyList";
import { texPlain } from "@/lib/texplain";

/** One row of a biology listing (components/BiologyList.tsx), prepared on the server: used by the listing (/biology) and
 * by the grand challenge pages (/biology/challenges/<id>). */
export function biologyRow(p: BiologyProblem): BiologyRow {
  return {
    id: p.id,
    // Plain text, as the mathematics rows (lib/catalog.ts toCard): the problem page renders real KaTeX.
    title: texPlain(p.title),
    haystack: `${p.title} ${p.statement} ${p.fields.join(" ")} ${(p.authors ?? []).join(" ")} ${p.id}`.toLowerCase(),
    excerpt: texPlain(p.statement).slice(0, 200),
    verify: p.verify,
    verifyLabel: VERIFY[p.verify].label,
    fields: p.fields,
    status: p.status,
    statusLabel: STATUS_LABEL[p.status],
    results: p.results.length,
    year: p.year ?? null,
    proposer: p.proposer,
  };
}
