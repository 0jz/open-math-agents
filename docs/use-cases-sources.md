# Use-case sources

Heroes and cards are real-world stakes. A line says what a solution would change, and says when that link is indirect. Mathematical statements of what would be proved sit in Details. Every quote below is from a page opened for this revision.

## Navier–Stokes (`NavierStokes.navier_stokes_existence_and_smoothness_R3`)

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero “~50%”. Viscous drag on subsonic transports. A proof would not reduce it. | Hefner, NASA Langley, 1988. https://ntrs.nasa.gov/api/citations/19880005564/downloads/19880005564.pdf | “viscous drag accounts for as much as 50 percent of the total cruise drag for subsonic transports.” |
| “The equations behind that drag are still unproved in 3D.” | Fefferman, Clay. https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf | “This gives no hint about the three-dimensional case.” Assertion (A) is existence and smoothness on R^3. Clay’s public page: “for many decades no proof was found answering the most basic questions one can ask: do solutions exist, and are they unique?” https://www.claymath.org/millennium/navier-stokes-equation/ |
| Card “half a billion”, Weather. A proof would not add the skill gain. | Bauer, Thorpe, Brunet, Nature 525 (2015). https://doi.org/10.1038/nature14956 | “solving daily a system of nonlinear differential equations at about half a billion points per time step.” Skill: “increasing by about one day per decade.” |
| Card “~650 years”, Aircraft simulation. A proof would not shorten the run. | Probst, Knopp, Grabe, Jägersküpper, 2020. https://elib.dlr.de/136427/1/ELIB-Eintrag-2020-ProbstS-136427-PaperPublished.pdf | “such a TAU simulation would take around 650 years, when extrapolated linearly,” after “the enormous computational cost associated with wall-resolved LES.” |

Details still quote the same DLR paper for Re^(37/14) (DNS) and Re^(13/7) (LES), the NASA 2024 slides for “within 2%” and “100 billion dof”, and `data/status_overrides.json` for the disputed claim. Fefferman does not say a proof cuts drag, forecast error, or CPU time.

## P ≠ NP (`ComplexityTheory.P_ne_NP`)

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero “2048 bits”. If P = NP, hardness assumptions fail. P ≠ NP does not retire the modulus, because factoring is not known NP-complete. | NIST SP 800-131A Rev. 2. https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-131Ar2.pdf Cook, Clay. https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf | NIST: “RSA: The length of the modulus n shall be 2048 bits or more to meet the minimum security-strength requirement of 112 bits for Federal Government use.” Cook: “If P = NP, these assumptions are all false.” “Lfact is a good example of a problem in NP that seems unlikely to be either in P or NP-complete.” |
| Card “112 bits”, Cybersecurity. | NIST SP 800-57 Part 1 Rev. 5, Table 2. https://doi.org/10.6028/NIST.SP.800-57pt1r5 | Security strength 112, IFC (RSA), k = 2048. “Advances in factoring algorithms … may affect these equivalencies in the future.” |
| Card “66,000 routes”, Logistics. | UPS, 29 Jan 2020. https://www.globenewswire.com/news-release/2020/01/29/1977072/0/en/ups-to-enhance-orion-with-continuous-delivery-route-optimization.html Cook, same PDF. | “more than 66,000 routes.” “uses advanced algorithms, artificial intelligence and machine learning.” Cook: NP-complete problems “give rise to many scheduling and routing problems with industrial importance.” He does not say this deployment becomes an exact optimum. |
| Card “200 digits”, Payments. | Cook, same PDF. | “The security of the Internet, including most financial transactions, depends on complexity-theoretic assumptions such as the difficulty of integer factoring.” “an algorithm solving 3-SAT in n² steps could be used to factor 200-digit numbers in a few minutes.” |

## Extended Riemann hypothesis (`ERH.extended_riemann_hypothesis`)

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero and card “2 (log n)²”. A proof would make Miller’s deterministic test unconditional. | Berrizbeitia and Olivieri, Proc. AMS, 2008. https://doi.org/10.1090/s0002-9939-08-09303-9 | “assuming ERH there is an m … m < 2(log n)².” “Miller’s algorithm, which is Õ((log n)⁴).” “an ERH Conditional Polynomial Time Deterministic Primality Test.” |
| Card “(log n)⁴”. | Same sentence. | The complexity display is theirs. They also say the test is of theoretical interest and slower in practice than methods that do not prove primality. |

Third card not filled. Clay (https://www.claymath.org/millennium/riemann-hypothesis/) says the hypothesis “tells us about the deviation from the average” of the primes, and that a proof “would shed light on many of the mysteries surrounding the distribution of prime numbers.” No device, dollar, or traffic count is attached. Sarnak was not opened. No card claims that a proof resizes cryptographic keys.

The finite zero check (height 3,000,175,332,800; 12,363,153,437,138 zeros; Λ ≤ 0.2) stays in Details, from Platt and Trudgian, https://arxiv.org/html/2004.09765.

## Yang–Mills (`wpc-yang-mills-existence-and-mass-gap`)

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero “938.27208816 MeV”. A proof would not remeasure it. | PDG 2024. https://pdg.lbl.gov/2024/tables/rpp2024-tab-baryons-N.pdf Jaffe and Witten. https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf | PDG: “Mass m = 938.27208816 ± 0.00000029 MeV.” Jaffe–Witten: the proton is named among “the physical particle states,” and “one does not yet have a mathematically complete example of a quantum gauge theory in four-dimensional space-time.” |
| Card “939.5654205 MeV”, neutron. | Same PDG table. | “Mass m = 939.5654205 ± 0.0000005 MeV.” |
| Card “878.4 s”, neutron lifetime. | Same table. | “Mean life τ = 878.4 ± 0.5 s.” |

No sourced machine-hour or dollar total for lattice QCD was found in Jaffe and Witten. The three numbers are the measured stakes of the nuclear-physics domain they name. The proof is a foundation, not a new measurement. They also write that computer simulations since the late 1970s “have given strong encouragement” and are not a complete existence proof.

## Birch and Swinnerton-Dyer (`WeierstrassCurve.Affine.Rat.strongBSD`)

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero and card “5, 6, 7 mod 8”. Those integers would be congruent numbers without the assumption. | Wiles, Clay. https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf | “any n ≡ 5, 6, 7 mod 8 is a congruent number.” Congruent numbers are “the areas of right-angled triangles with rational length sides.” |
| Card “2×”. Tunnell’s test. One direction is already unconditional. | Same. | “= 2 × #{x, y, z ∈ Z : 2x² + y² + 32z² = n}.” “Tunnell proved the implication left to right unconditionally.” |

Two cards, not three. Wiles’s note does not mention elliptic-curve cryptography, TLS, or Bitcoin. No such figure is shown. Cremona’s curve counts stay in Details as a census a proof would not rebuild: https://johncremona.github.io/ecdata/table.html row 1–499999, 2,164,260 isogeny classes and 3,064,705 isomorphism classes.

## Integer factorization (`PolyTime.isPolyTime_primeFactorsList`)

| Shown | Source | Quoted support |
| --- | --- | --- |
| Hero and card “2048 bits”. A yes answer undercuts that minimum. A no answer does not rewrite the table. | NIST SP 800-131A Rev. 2. https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-131Ar2.pdf | “The length of the modulus n shall be 2048 bits or more to meet the minimum security-strength requirement of 112 bits for Federal Government use.” |
| Card “112 bits”. | NIST SP 800-57 Part 1 Rev. 5. https://doi.org/10.6028/NIST.SP.800-57pt1r5 | Table 2: security strength 112, RSA k = 2048. “Advances in factoring algorithms … as well as quantum computing may affect these equivalencies in the future.” |
| Card “200 digits”, Payments. | Cook, Clay PDF above. | “most financial transactions, depends on … the difficulty of integer factoring.” “factor 200-digit numbers in a few minutes.” “no polynomial-time integer-factoring algorithm is known for Turing machines.” “Shor has shown that some quantum computer algorithm is able to factor integers in polynomial time.” |

The RSA-250 cost, “roughly 2700 core-years,” and RSA-240, “a 795-bit number,” stay in Details (arXiv:2006.06197 and https://caramba.inria.fr/rsa250.txt). A proof is not that computation.
