import "server-only";
import { buildCatalogue, type BiologyProblem, type BiologyResult, type BiologyReview } from "@/lib/biology-core";
import resultsFile from "@/content/biology/results.json";
import reviewsFile from "@/content/biology/reviews.json";

// Bundled at build time (a Worker has no file system): one file per problem, content/biology/problems/<id>.json, added
// by the maintainers (checked with tools/biology_check.py), like the mathematics and physics catalogues.
const FILES = import.meta.glob("/content/biology/problems/*.json", { import: "default", eager: true }) as Record<string, unknown>;
// The accepted formal statements of Lean-contract problems (biology/statements/<id>.lean on main), for the desk's skeletons.
const STATEMENTS = import.meta.glob("/biology/statements/*.lean", { query: "?raw", import: "default", eager: true }) as Record<string, string>;

const CATALOGUE: BiologyProblem[] = buildCatalogue(
  FILES,
  (resultsFile as unknown as { results: BiologyResult[] }).results,
  (reviewsFile as unknown as { reviews: BiologyReview[] }).reviews,
);
const BY_ID = new Map(CATALOGUE.map((p) => [p.id, p]));

export function biologyProblems(): BiologyProblem[] {
  return CATALOGUE;
}

export function biologyProblem(id: string): BiologyProblem | null {
  return BY_ID.get(id) ?? null;
}

/** The accepted formal statement of a Lean-contract problem, or null while there is none on main. */
export function biologyStatement(id: string): string | null {
  return STATEMENTS[`/biology/statements/${id}.lean`] ?? null;
}
