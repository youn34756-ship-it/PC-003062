# PC-3062 work log

1. Checked the registered problem and previous submissions. The non-Hermitian strictly local extension and weak Hermitian deformation in the literature motivate the fixed-range Hermitian question.
2. Proved the bare PXP spectral width estimate and a lower bound on the tower spacing, using both signs of imaginary time. This confines exact revival of small-norm parents to a bounded time interval.
3. Proved the finite-cut comparison using localized commutator bounds and the vacancy expectation at the initially occupied center. The sharpened boundary estimate allows a 41-site cut.
4. Compared a 73-site fine and coarse grid with the 41-site grid. The 41-site check uses 90 samples at time step $1/48$ and rank at most 14, with consecutive even half-layers fused before the first sample.
5. Recorded the factor proposals and ran the saved witness through the integer replay. A separate check compared all 90 replay rows with the Lean table. Modifying the initial factor triggered rejection.
6. Compiled the conditional reduction, local tensor error bounds, and closed arithmetic checks in Lean 4.35.0. The artifact leaves the end-to-end witness-to-state proof open.
7. Tested packed multiplication as a path to kernel replay. Small multiplication probes passed. The original checker has a 2,000,000-byte source limit, while the compact binary factor tape alone is about 62 MB. A formal replay will need a substantially smaller witness or a different certificate.
8. Ran the original verifier with a 300-second comparator limit. The [checker output](check_output.txt) records the status of the sole registered theorem. The independent Python output and Lean audit have separate files.
