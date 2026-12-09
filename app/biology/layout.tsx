import { notFound } from "next/navigation";
import { BIOLOGY_ENABLED } from "@/lib/flags";
import { PHYSICS_SECTION_CSS } from "@/lib/physics-style";

/** The biology section exists only when NEXT_PUBLIC_BIOLOGY=1 at build time; otherwise every /biology page is a 404.
 * It ships the physics section's few extra styles (lib/physics-style.ts PHYSICS_SECTION_CSS) and uses the physics
 * pages' classes (phys-*), so that biology looks exactly like physics and mathematics. */
export default function BiologyLayout({ children }: { children: React.ReactNode }) {
  if (!BIOLOGY_ENABLED) notFound();
  return <><style dangerouslySetInnerHTML={{ __html: PHYSICS_SECTION_CSS }} />{children}</>;
}
