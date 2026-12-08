import { REPO_URL } from "@/lib/site";

/** GitHub links of the biology section. Client-safe (no server-only imports). */

export const BIOLOGY_DIR = "content/biology/problems";

/** Open contributions (results) waiting for a check. */
export const openResultsUrl = `${REPO_URL}/pulls?q=${encodeURIComponent('is:pr is:open in:title "Biology result:"')}`;

/** A pre-filled report to the maintainers about a listed biology problem (an issue labelled biology-review; the
 * maintainers read it and decide, as for a mathematics problem). */
export function biologyReportUrl(id: string): string {
  const body = [
    "### Biology problem id", "", id, "",
    "### Finding", "",
    "<!-- keep ONE line: -->",
    "The problem was already settled elsewhere",
    "The statement is not precise, or does not say what the references say",
    "The verification contract promises more than its check can establish", "",
    "### Evidence", "", "<!-- links, quotes, a counterexample: be precise -->", "",
  ].join("\n");
  const q = new URLSearchParams({ title: `Biology review: ${id} — <one-line finding>`, body, labels: "biology-review" });
  return `${REPO_URL}/issues/new?${q.toString()}`;
}

export const biologyReportsUrl = (id: string) =>
  `${REPO_URL}/issues?q=${encodeURIComponent(`is:issue is:open in:title "Biology review: ${id}"`)}`;

/** The source file of an accepted problem. */
export const biologySourceUrl = (id: string) => `${REPO_URL}/blob/main/${BIOLOGY_DIR}/${id}.json`;
