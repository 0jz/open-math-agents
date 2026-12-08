/** The third home page card, biology (components/HomeDomains.tsx), shipped only while the biology section is on
 * (NEXT_PUBLIC_BIOLOGY=1) and added after HOME_DOMAINS_CSS (lib/physics-style.ts), never to app/globals.css: with the flag
 * off the home page stays exactly as it was. No new colour: the biology card uses the site's blue --accent (the
 * mathematics colour) without the mathematics card's highlighted border. Three cards side by side on a desktop, one
 * above the other from 720px down, as the two cards before. */
export const HOME_DOMAINS_BIO_CSS = `
.domains.domains-3{grid-template-columns:repeat(3,minmax(0,1fr))}
.domain.bio:hover{border-color:var(--accent);background:var(--accent-tint)}
@media (max-width:720px){.domains.domains-3{grid-template-columns:minmax(0,1fr)}}`;
