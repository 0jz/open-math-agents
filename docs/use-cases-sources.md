# Use-case sources

Heroes and cards state a consequence of a solution. Counts of what is already true (simulation cost, routes already run, zeros already checked, curves already tabulated, core-years already spent) are only in Details.

## NavierStokes.navier_stokes_existence_and_smoothness_R3

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero “3D”. “In two dimensions the same existence statements have been known since Ladyzhenskaya.” | Fefferman, Clay. https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf | “In two dimensions, the analogues of assertions (A) and (B) have been known for a long time (Ladyzhenskaya). This gives no hint about the three-dimensional case.” Assertion (A) is “Existence and smoothness of Navier–Stokes solutions on R^3”. |
| “A proof would decide all-time smoothness in 3D.” “Short-time smooth solutions are already known.” | Same. | “For initial data u₀(x) not assumed to be small, it is known that (A) and (B) hold … if the time interval [0, ∞) is replaced by a small time interval [0, T).” “A fundamental problem in analysis is to decide whether such smooth, physically reasonable solutions exist.” |
| Card “all t ≥ 0”. “A proof of statement (A) extends that to the whole half-line.” | Same. | (A) asks for smooth p and u on R^3 × [0, ∞). The partial result stops at [0, T). |
| Card “any smooth u₀”. “Statement (A) is known when the initial velocity is small.” | Same. | “In three dimensions, it is known that (A) and (B) hold provided the initial velocity u₀ satisfies a smallness condition.” (A) itself is for any smooth divergence-free u₀ satisfying the decay (4), with f identically zero. |
| Card “bounded energy”. “If a solution blew up at a finite time, the velocity would become unbounded.” | Same. | “For the Navier–Stokes equations (ν > 0), if there is a solution with a finite blowup time T, then the velocity becomes unbounded near the blowup time.” (A) also requires the bounded-energy condition (7). |
| Details, ≈650 years, wall-resolved LES of one wing. | Probst, Knopp, Grabe, Jägersküpper, LNCS 11997 (2020). https://elib.dlr.de/136427/1/ELIB-Eintrag-2020-ProbstS-136427-PaperPublished.pdf | “such a TAU simulation would take around 650 years, when extrapolated linearly,” after “the enormous computational cost associated with wall-resolved LES,” for one wing near an A350 at Re = 30×10^6, on a cluster with “almost 5 million cores”. |
| Details, Re^(37/14) for DNS and Re^(13/7) for wall-bounded LES. The 650 years is the LES figure. | Same paper, section 2. | DNS: “N scales with ∼ Re^(37/14) in wall-bounded flow.” LES: “the number of grid points scaling roughly as N ∼ Re^(13/7).” |
| Details, within 2%. | NASA slides, AIAA Aviation 2024. https://www.cfd2030.com/Aviation24/CFD-2030-Aviation-2024-Malik-10-Years-Since-CFD-Vision-2030.pdf | “Different WMLES codes (charLES, LAVA, FUN3D) yielded CLmax results within 2% of each other for CRM-HL configuration.” |
| Details, 100 billion dof, “hero” simulation. | Same slides. | “GE’s simulation of fan blade, using 100 billion dof, is a “hero” simulation and perhaps the first application of WRLES to practical design.” |
| Details, about one day per decade, and initial-condition limits. | Bauer, Thorpe, Brunet, Nature 525 (2015). https://doi.org/10.1038/nature14956 | “forecast skill in the range from 3 to 10 days ahead has been increasing by about one day per decade: today’s 6-day forecast is as accurate as the 5-day forecast ten years ago.” “Poincaré recognized that forecasts of nonlinear systems can vastly differ if small perturbations are applied to the initial conditions.” “unstable systems have finite, state dependent limits of predictability.” |
| Details, claimed and not verified. | `data/status_overrides.json`. | “the Clay Institute lists the problem as under review, not solved.” |
| What a proof would not change: the 650-year LES cost and the measured forecast-skill rate. | DLR and Nature, as above. | Those sentences describe computations and forecast skill that already exist. Fefferman does not say a proof shortens them. |

## ComplexityTheory.P_ne_NP

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero “200 digits”. | Cook, Clay. https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf | “an algorithm solving 3-SAT in n² steps could be used to factor 200-digit numbers in a few minutes.” |
| “Proving this page (P ≠ NP) rules that collapse out. It does not, by itself, prove that factoring is hard.” | Same. | “If P = NP, these assumptions are all false.” Factoring: “Lfact is a good example of a problem in NP that seems unlikely to be either in P or NP-complete.” |
| Card “a few minutes”. | Same sentence as the hero. | The n² 3-SAT sentence. This card is labeled as the P = NP side. |
| Card “reasonable length”. | Same. | “it would transform mathematics by allowing a computer to find a formal proof of any theorem that has a proof of reasonable length, since formal proofs can easily be recognized in polynomial time.” |
| Card “300 problems”. | Same. | “The book [15] provides an excellent reference to the subject, with 300 NP-complete problems listed in the appendix.” “If L is NP-complete and L ∈ P, then P = NP,” so P ≠ NP means no NP-complete problem is in P. |
| Details, UPS miles, gallons, routes, stops, and the wording “advanced algorithms, artificial intelligence and machine learning.” | UPS, 29 Jan 2020. https://www.globenewswire.com/news-release/2020/01/29/1977072/0/en/ups-to-enhance-orion-with-continuous-delivery-route-optimization.html | “saved UPS about 100 million miles and 10 million gallons of fuel per year.” “more than 66,000 routes.” “an average of 135 stops each day.” “ORION is a proprietary technology that uses advanced algorithms, artificial intelligence and machine learning.” These are context, not a gain from a proof. |
| Details, 400 students and 100 places. | https://www.claymath.org/millennium/p-vs-np/ | “four hundred university students” and “only one hundred of the students will receive places.” “greater than the number of atoms in the known universe.” |

## ERH.extended_riemann_hypothesis

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero “all x > 59” and the ceiling 2.169×10^25. | Platt and Trudgian. https://arxiv.org/html/2004.09765 | They quote Schoenfeld: “\|ψ(x)−x\| ≤ (1/(8π)) x^(1/2) log² x, (x > 59).” Corollary 1 gives that shape only up to 2.169×10^25, from a finite height. A proof of the Riemann hypothesis is what Schoenfeld assumes for every such x. |
| Exact height 3,000,175,332,800 and 12,363,153,437,138 zeros, in the details. | Same, Theorem 1. | “The Riemann hypothesis is true up to height 3,000,175,332,800. That is, the lowest 12,363,153,437,138 non-trivial zeroes ρ have Re ρ = 1/2.” |
| Card “√x log² x” and the factor 1/(8π). | Same Schoenfeld quotation. | The displayed inequality is that quotation. |
| Card “Λ ≤ 0”, and “the height check only reaches Λ ≤ 0.2”. | Same paper. | “The Riemann hypothesis is equivalent to the statement that Λ ≤ 0.” Corollary 2: “We have Λ ≤ 0.2.” |
| Card “every zero”. | Clay. https://www.claymath.org/millennium/riemann-hypothesis/ | “The Riemann hypothesis tells us about the deviation from the average.” “A proof that it is true for every interesting solution would shed light on many of the mysteries surrounding the distribution of prime numbers.” |
| “every number field” in the hero sentence. | This problem’s statement in `data/catalog.json` for `ERH.extended_riemann_hypothesis`. | “for every number field K, all zeros of the Dedekind zeta function ζ_K in the critical strip have real part 1/2.” The Riemann zeta function is the case K = Q. |
| Details, 7.5 million core hours. | Platt and Trudgian, section 2. | “In total we used some 7.5 million core hours on 3.6 GHz Intel Xeon processors.” Context only. |
| Status: classical RH recorded as proved; this page still open. | `data/status_overrides.json` and the Lean FRO post. https://leanprover-community.github.io/blog/posts/riemann-hypothesis/ | The override: “this statement, for the Dedekind zeta function of every number field, is not covered.” The post certifies Mathlib’s `RiemannHypothesis`, which is the classical statement. |

No sourced count of “theorems that assume RH” was found that I was willing to put on a card. The three cards are Schoenfeld’s bound, the de Bruijn–Newman constant, and Clay’s “every interesting solution.”

## wpc-yang-mills-existence-and-mass-gap

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero “Δ > 0”. | Jaffe and Witten. https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf | “Prove that for any compact simple gauge group G, a non-trivial quantum Yang–Mills theory exists on R^4 and has a mass gap Δ > 0.” “A quantum field theory has a mass gap Δ if H has no spectrum in the interval (0, Δ) for some Δ > 0. The supremum of such Δ is the mass m, and we require m < ∞.” |
| “no such example exists yet.” | Same. | “one does not yet have a mathematically complete example of a quantum gauge theory in four-dimensional space-time.” |
| Card “exp(−C\|x−y\|)”. | Same, section 5. | “For any positive constant C < Δ … \|⟨Ω, O(x) O(y) Ω⟩\| ≤ exp(−C\|x−y\|)” at large separation. |
| Card “4D” / every compact simple gauge group. | The two sentences above. | Existence on R^4 for any compact simple G, and the “no complete example” sentence. |
| Details, proton and neutron masses and the neutron lifetime. What a proof would not measure. | PDG 2024 baryon summary. https://pdg.lbl.gov/2024/tables/rpp2024-tab-baryons-N.pdf | “Mass m = 938.27208816 ± 0.00000029 MeV” (proton). “Mass m = 939.5654205 ± 0.0000005 MeV” (neutron). “Mean life τ = 878.4 ± 0.5 s”. Jaffe and Witten do not say a proof computes these. |
| Confinement is not the prize statement. | Same Clay PDF, section 1 versus section 4. | Quark confinement is property (2) in the introduction. The problem to prove is existence plus a mass gap. |

No MeV value of Δ appears in that statement. None is shown.

## WeierstrassCurve.Affine.Rat.strongBSD

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero “5, 6, 7 mod 8”. | Wiles, Clay. https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf | “Assuming the Birch and Swinnerton-Dyer conjecture … one can show that any n ≡ 5, 6, 7 mod 8 is a congruent number.” |
| “rank” equals “the order of vanishing” at s = 1. | Same. | “L(C, s) = c(s − 1)^r + higher order terms with c ≠ 0 and r = rank(C(Q)).” |
| Card “leading term” / Tate–Shafarevich. | Same. | The note writes the full leading-coefficient formula, including the order of the Tate–Shafarevich group. The weak conjecture is the rank statement alone. |
| Card “2 ×”. | Same. | “n is a congruent number ⇐⇒ #{x, y, z ∈ Z : 2x² + y² + 8z² = n} = 2 × #{x, y, z ∈ Z : 2x² + y² + 32z² = n}.” “Tunnell proved the implication left to right unconditionally.” The other direction assumes the conjecture. |
| Details, 2,164,260 isogeny classes, ranks, 3,064,705 curves. | https://johncremona.github.io/ecdata/table.html | Row N = 1–499999: 2164260 classes; ranks 790258, 1086046, 279056, 8899, 1; 3064705 isomorphism classes. Context: a proof would not rebuild this table. |

## PolyTime.isPolyTime_primeFactorsList

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero “2048 bits” and “112”. | NIST SP 800-57 Part 1 Rev. 5, Table 2. https://doi.org/10.6028/NIST.SP.800-57pt1r5 | Security strength 112, column IFC (RSA): k = 2048. “k is the size of the modulus n” and “is commonly considered to be the key size.” |
| “A yes answer … says a polynomial-time Turing algorithm exists.” | The problem is that decision. Cook, same PDF. | “no polynomial-time integer-factoring algorithm is known for Turing machines.” “Shor has shown that some quantum computer algorithm is able to factor integers in polynomial time.” |
| Card “200 digits” / “a few minutes”. | Cook. | The n² 3-SAT sentence. Labeled as his illustration of an efficient method, not as a theorem that every polynomial-time algorithm runs in minutes. |
| Details, ≈2,700 core-years, 2,450 and 250, RSA-240 at 795 bits, number-field sieve. | arXiv:2006.06197 and https://caramba.inria.fr/rsa250.txt | “roughly 2700 core-years, including 2450 core-years for the sieving step and 250 core-years for the linear algebra step.” Abstract: “RSA-240, a 795-bit number.” Announcement: “performed with the Number Field Sieve algorithm.” A proof would not be this computation. |

Not shown: an 829-bit label for RSA-250. The appendix passage that was read does not print it.
