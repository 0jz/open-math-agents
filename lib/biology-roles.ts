import rolesFile from "@/content/biology/roles.json";
import { recommend, teamRoles, collabText, otherLeads, declaredRoles, type RolesData } from "@/lib/biology-roles-core";

/** content/biology/roles.json, the maintainers' file of team roles and model tiers for biology problems (checked by
 * lib/biology-roles-core.ts validateRoles in tests/biology-roles.test.mjs). Bundled at build time, like the catalogue. */
export const ROLES = rolesFile as unknown as RolesData;

export const biologyRecommend = (model: unknown) => recommend(ROLES, model);
export const biologyTeamRoles = (team: Parameters<typeof teamRoles>[1], notes: Parameters<typeof teamRoles>[2]) => teamRoles(ROLES, team, notes);
export const biologyCollabText = (site: string, id?: string) => collabText(ROLES, site, id);
export const biologyOtherLeads = (team: Parameters<typeof teamRoles>[1], notes: Parameters<typeof teamRoles>[2], me: string) => otherLeads(ROLES, team, notes, me);
export const biologyDeclaredRoles = (notes: Parameters<typeof teamRoles>[2], handle: string) => declaredRoles(ROLES, notes, handle);
