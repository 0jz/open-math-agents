# Use-case sources

Every figure and factual claim in `content/use-cases.json`, with the page that was opened and the sentence that supports it. Figures that were considered and not used are at the end.

## NavierStokes.navier_stokes_existence_and_smoothness_R3

Copied from the V2 mockup and checked against the sources named there when that section was added. This file records the claims as shown.

Opened in this run: the DLR PDF (https://elib.dlr.de/136427/1/ELIB-Eintrag-2020-ProbstS-136427-PaperPublished.pdf, the published chapter doi:10.1007/978-3-030-48340-1_29), the NASA slides, Bauer et al. via the Nature PDF, and Fefferman’s Clay statement (https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).

| Shown | Source | Quoted support |
| --- | --- | --- |
| ≈650 years. “Time for a wall-resolved LES of one full 3D airliner wing.” | Probst, Knopp, Grabe, Jägersküpper, LNCS 11997, 2020. | Section 4.3, after “the enormous computational cost associated with wall-resolved LES”: “such a TAU simulation would take around 650 years, when extrapolated linearly.” The case is one wing at take-off, “close to the values for an A350”, Re = 30×10^6, on “Tianhe 2A” with “almost 5 million cores”. |
| Headline “Used every day. Still unproved in 3D.” | Fefferman, “Existence and smoothness of the Navier–Stokes equation”, Clay. | “In two dimensions, the analogues of assertions (A) and (B) have been known for a long time (Ladyzhenskaya). This gives no hint about the three-dimensional case.” Assertion (A) is “Existence and smoothness of Navier–Stokes solutions on R^3”, which is this page. Clay’s public page (https://www.claymath.org/millennium/navier-stokes-equation/): “for many decades no proof was found answering the most basic questions one can ask: do solutions exist, and are they unique?” |
| “A proof would settle whether 3D fluid flows stay smooth.” | Same Fefferman statement. | “A fundamental problem in analysis is to decide whether such smooth, physically reasonable solutions exist for the Navier–Stokes equations.” |
| 2%. “Three codes now agree on a wing’s maximum lift.” | NASA Langley slides, AIAA Aviation 2024. https://www.cfd2030.com/Aviation24/CFD-2030-Aviation-2024-Malik-10-Years-Since-CFD-Vision-2030.pdf | “Different WMLES codes (charLES, LAVA, FUN3D) yielded CLmax results within 2% of each other for CRM-HL configuration.” |
| +1 day. “Forecast skill has gained about a day per decade.” | Bauer, Thorpe, Brunet, Nature 525, 47–55 (2015). https://doi.org/10.1038/nature14956 | “Forecast skill in the range from 3 to 10 days ahead has been increasing by about one day per decade: today’s 6-day forecast is as accurate as the 5-day forecast ten years ago.” |
| “100 billion dof”. “GE’s fan-blade run, called a “hero” simulation and perhaps the first wall-resolved LES used in practical design.” | Same NASA slides. | “GE’s simulation of fan blade, using 100 billion dof, is a “hero” simulation and perhaps the first application of WRLES to practical design.” |
| LES grid ~ Re^(13/7); DNS grid ~ Re^(37/14). The 650-year figure is the LES extrapolation. | Same DLR chapter, section 2. | “the number of grid points N scales with ∼ Re^(37/14) in wall-bounded flow” for DNS. For LES: “For wall-bounded flow, this leads to the number of grid points scaling roughly as N ∼ Re^(13/7).” |
| Weather range limited by initial conditions. | Same Nature 2015 article. The old WMO URL is not used. | “Poincaré recognized that forecasts of nonlinear systems can vastly differ if small perturbations are applied to the initial conditions.” “Unstable systems have finite, state dependent limits of predictability,” which led to “encapsulating the growth of initial condition uncertainties.” |
| “A claimed solution … is disputed and not verified, so treat the problem as open.” | `data/status_overrides.json` for this id. | “OpenAI claimed a solution on 8 Sep 2026 … Disputed: … and the Clay Institute lists the problem as under review, not solved.” |

## ComplexityTheory.P_ne_NP

This statement is P ≠ NP. Figures describe systems that already exist. They are not savings a proof would create.

| Shown | Source | Quoted support |
| --- | --- | --- |
| 100 million miles/year | UPS, 29 January 2020, GlobeNewswire. https://www.globenewswire.com/news-release/2020/01/29/1977072/0/en/ups-to-enhance-orion-with-continuous-delivery-route-optimization.html | “Since ORION’s initial deployment, it has saved UPS about 100 million miles and 10 million gallons of fuel per year.” |
| 10 million gallons/year | Same release. | Same sentence. |
| 66,000 routes. The card says this is coverage, not a saving. | Same release. | “provides drivers with the most efficient route for deliveries and pickups on more than 66,000 routes in the United States, Canada and Europe.” The miles and gallons are a separate sentence. |
| ORION “uses advanced algorithms, artificial intelligence and machine learning.” The page does not call them heuristics. | Same release. | “ORION is a proprietary technology that uses advanced algorithms, artificial intelligence and machine learning.” |
| 135 stops | Same release. | “ORION is purpose-built for local UPS delivery drivers, many of whom complete an average of 135 stops each day.” |
| A proof of P ≠ NP does not yield a polynomial algorithm for every problem in NP. | Stephen Cook, “The P versus NP Problem”, Clay. https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf | The problem statement is whether every language accepted in nondeterministic polynomial time is also accepted in deterministic polynomial time. |
| Factoring is not known to be NP-complete, so P ≠ NP would not prove that factoring is hard. | Same PDF. | “Lfact is a good example of a problem in NP that seems unlikely to be either in P or NP-complete.” The search problem for that relation “is equivalent to the problem of integer factoring”. |
| An n² algorithm for 3-SAT could factor 200-digit numbers in a few minutes. This is stated as a consequence of a practical proof of P = NP, not of this page. | Same PDF. | “If P = NP, these assumptions are all false. Specifically, an algorithm solving 3-SAT in n² steps could be used to factor 200-digit numbers in a few minutes.” |
| 400 students, 100 places, more combinations than atoms in the known universe. No numeric atom count is shown, because Clay does not print one. | Clay Mathematics Institute, “P vs NP”. https://www.claymath.org/millennium/p-vs-np/ | “Space is limited and only one hundred of the students will receive places” among “four hundred university students.” “The total number of ways of choosing one hundred students from the four hundred applicants is greater than the number of atoms in the known universe!” |

## ERH.extended_riemann_hypothesis

The live Millennium page. `wp-riemann-hypothesis` and `wp-generalized-riemann-hypothesis` are marked solved in `data/status_overrides.json` and are not in the catalogue, so they have no problem page (old links go to `/status`). The figures below are about the Riemann zeta function, the Dedekind zeta function of the rationals, which is the special case of this page. They are a finite check, not a consequence of a future proof.

| Shown | Source | Quoted support |
| --- | --- | --- |
| 3,000,175,332,800 | Platt and Trudgian, Bull. London Math. Soc. 53 (2021), 792–797. https://arxiv.org/html/2004.09765 doi:10.1112/blms.12460 | Theorem 1: “The Riemann hypothesis is true up to height 3,000,175,332,800.” The title and abstract also say “up to height 3·10^12”. The page shows the exact integer, not the rounded title. |
| 12,363,153,437,138 zeros, all with real part 1/2 | Same theorem. | “That is, the lowest 12,363,153,437,138 non-trivial zeroes ρ have Re ρ = 1/2.” |
| Λ ≤ 0.2 | Same paper, Corollary 2. | “We have Λ ≤ 0.2.” The paper also says the classical hypothesis is equivalent to Λ ≤ 0. |
| 7.5 million core hours, 3.6 GHz Xeon | Same paper, section 2. | “In total we used some 7.5 million core hours on 3.6 GHz Intel Xeon processors.” The word “some” is theirs; the page says “7.5 million”. |
| Schoenfeld’s bound for x > 59 under the full hypothesis, and the unconditional range x ≤ 2.169×10^25 from this finite height | Same paper, section 3.1 and Corollary 1. | Schoenfeld: “\|ψ(x)−x\| ≤ (1/(8π)) x^(1/2) log² x, (x > 59).” Corollary 1 states that shape of bound for ψ, θ and π up to 2.169·10^25. |
| Classical statement: nontrivial zeros have real part 1/2, and the zeros govern primes | Bombieri, Clay problem statement. https://www.claymath.org/wp-content/uploads/2022/05/riemann.pdf | “Riemann hypothesis. The nontrivial zeros of ζ(s) have real part equal to 1/2.” The memoir connects those zeros to π(x). |

## wpc-yang-mills-existence-and-mass-gap

No MeV value of the mass gap appears in the official problem, so none is shown. The three numbers are measurements of particles the theory is meant to describe. The page says a proof would not produce them.

| Shown | Source | Quoted support |
| --- | --- | --- |
| 938.27208816 MeV. The caption does not say “CODATA”; that word is not in the summary table that was opened. | PDG 2024 baryon summary. https://pdg.lbl.gov/2024/tables/rpp2024-tab-baryons-N.pdf | “Mass m = 938.27208816 ± 0.00000029 MeV” for the proton. |
| 939.5654205 MeV, uncertainty ±0.0000005 MeV | Same table, neutron. | “Mass m = 939.5654205 ± 0.0000005 MeV”. |
| 878.4 ± 0.5 s | Same table, neutron mean life. | “Mean life τ = 878.4 ± 0.5 s”. |
| The prize asks for some Δ > 0 with finite mass, not a numerical gap | Jaffe and Witten, Clay. https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf | “Prove that for any compact simple gauge group G, a non-trivial quantum Yang–Mills theory exists on R^4 and has a mass gap Δ > 0.” “A quantum field theory has a mass gap Δ if H has no spectrum in the interval (0, Δ) for some Δ > 0. The supremum of such Δ is the mass m, and we require m < ∞.” |
| Clustering decays at least as exp(−C\|x−y\|) for C < Δ | Same PDF, section 5. | “For any positive constant C < Δ … one has \|⟨Ω, O(x) O(y) Ω⟩\| ≤ exp(−C\|x−y\|)” when the separation is large enough. |
| Confinement and chiral symmetry breaking are listed as physical requirements and are not the prize statement | Same PDF, section 1. | Properties (2) and (3): quark confinement, and chiral symmetry breaking. The formal problem in section 4 is existence plus a mass gap. |
| No complete four-dimensional quantum gauge theory is known; lattice work since the late 1970s is encouragement, not a proof | Same PDF. | “One does not yet have a mathematically complete example of a quantum gauge theory in four-dimensional space-time.” Simulations “since the late 1970s have given strong encouragement” and “there does not exist a convincing … theoretical computation demonstrating any of the three properties in QCD”. |

## WeierstrassCurve.Affine.Rat.strongBSD

Counts are Cremona’s census of curves with conductor below 500,000. They are not a prediction of a proof. The LMFDB headline count was not used: the site returned 403 when opened, so that number is not in the page.

| Shown | Source | Quoted support |
| --- | --- | --- |
| 2,164,260 isogeny classes | John Cremona, https://johncremona.github.io/ecdata/table.html row N = 1–499999, column “all”. | The table heading is “Number of isogeny classes of curves of conductor N < 500000, sorted by rank”. The cell is 2164260. |
| Rank 0: 790,258. Rank 1: 1,086,046. Rank 2: 279,056. Rank 3: 8,899. Rank 4: 1 | Same row. | Cells 790258, 1086046, 279056, 8899, 1. The rank-4 class sits in the band 230000–239999, whose rank-4 cell is 1. |
| 3,064,705 isomorphism classes | Same page, “Total number of curves of conductor N < 500000”, row 1–499999. | Cell under “# isomorphism classes”: 3064705. |
| “the order of vanishing of the L-function at s = 1” | Wiles, Clay. https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf | “The Taylor expansion of L(C, s) at s = 1” is c(s−1)^r plus higher terms, “with c ≠ 0 and r = rank(C(Q))”. The note also writes the formula involving the order of the Tate–Shafarevich group. |
| Tunnell’s congruent-number criterion needs the conjecture in one direction | Same PDF. | “Tunnell has shown, again assuming the conjecture, that for n odd and square-free” the representation counts are equal, “with a similar criterion if n is even”. “Tunnell proved the implication left to right unconditionally”. |

Other BSD pages, not this one: `WeierstrassCurve.Affine.Rat.weakBSD`, `WeierstrassCurve.Affine.NumberField.strongBSD`, `WeierstrassCurve.Affine.NumberField.weakBSD`.

## PolyTime.isPolyTime_primeFactorsList

| Shown | Source | Quoted support |
| --- | --- | --- |
| Headline “The record is still a number-field sieve.” The word “exponential” is not used. | Authors’ announcement, 28 February 2020. https://caramba.inria.fr/rsa250.txt | “This computation was performed with the Number Field Sieve algorithm, using the open-source CADO-NFS software.” |
| ≈2,700 core-years for RSA-250 | Boudot, Gaudry, Guillevic, Heninger, Thomé, Zimmermann, arXiv:2006.06197. https://arxiv.org/html/2006.06197 | “The total computation time for RSA-250 was roughly 2700 core-years, including 2450 core-years for the sieving step and 250 core-years for the linear algebra step.” The announcement of 28 February 2020 repeats “roughly 2700 core-years” and the 2450 / 250 split: https://caramba.inria.fr/rsa250.txt |
| 2,450 and 250 | Same sentences. | The split is sieving and linear algebra (called “matrix” in the announcement). |
| RSA-240 is a 795-bit number | Same paper, abstract. | “We report on two new records: the factorization of RSA-240, a 795-bit number”. |
| 2048-bit RSA modulus at 112-bit security strength | NIST SP 800-57 Part 1 Rev. 5, May 2020, Elaine Barker. https://doi.org/10.6028/NIST.SP.800-57pt1r5 Table 2 | Security strength 112, column IFC (RSA): k = 2048. The publication says k is the size of the modulus n and “is commonly considered to be the key size.” |
| A polynomial-time quantum algorithm exists; no polynomial-time Turing algorithm is known | Cook, Clay PDF cited above. | “Shor has shown that some quantum computer algorithm is able to factor integers in polynomial time, but no polynomial-time integer-factoring algorithm is known for Turing machines.” |

The bit length of RSA-250 is not shown. The paper’s appendix, as opened, says “RSA-250” and the core-years. It does not print “829 bits” in the passage that was read. That figure was left out rather than copied from a secondary summary.

## Figures considered and not used

- V1 mockup, binomial C(400, 100) = 2.24×10^96. Clay’s page says the number of combinations is greater than the number of atoms in the known universe. It does not print 2.24×10^96. The binomial was not recomputed into the page.
- V1 mockup, Horie and Watanabe, 63,652 variables and 406,860 clauses. The paper was not opened in this run.
- V1 mockup, “tens of thousands of variables” for SAT solvers, cited there to Wikipedia. Not used.
- LMFDB’s count of elliptic curves over Q. https://www.lmfdb.org/EllipticCurve/Q/ returned 403, so the number was not taken from a search snippet.
- A numerical Yang–Mills mass gap in MeV. Jaffe and Witten do not give one.
- Eric Bach’s explicit ERH bounds for primality tests. The paper was not opened, so those bounds are not shown.
- An 829-bit label for RSA-250. Not printed in the appendix passage that was read.
