# Lux Proofs — INDEX

> Master catalogue of every proof artifact in this repository.
> Complements `README.md` (which gives the high-level inventory + run
> commands). Last regenerated: 2026-11-30.

## November 2026 Module-LWE assessment

**Status. The published construction does not establish a practical break of
Pulsar, Corona, or Quasar finality.** This assessment applies to the published
algorithm and the source parameters below. Mainnet policy activation and live
deployments require separate verification.

| Component | Evidence and scope |
|---|---|
| Pulsar-44/65/87 | The signing output uses the FIPS 204 verifier and parameter sets. Paper 1 §12.5 gives a vacuous rounded-sample failure bound at the three current parameter sets. Lean also checks failure of Theorem C’s large-modulus condition. CIRG also finds that the published algorithm is far more expensive than prior attacks on these standards. Threshold key generation, signing transcripts, and the existing proof assumptions retain their separate assurance status. |
| Corona | Ringtail-derived Module-LWE with ring degree 256, secret dimension 7, eight public rows, modulus `0x1000000004A01`, and a rounded group public key. Theorem C(c) covers some rounded samples, so rounding alone does not exclude it. This review does not establish its distribution and success hypotheses for Corona's live key-generation transcripts. The directly instantiated published filtration construction has the resource scale below. |
| Quasar | `VerifyConsensusCert` derives required evidence from the configured policy. The hybrid checkpoint policy permits Pulsar or its ML-DSA rollup alternative. Strict Quasar requires Pulsar and Corona along with Beam. The two lattice signatures share a hardness family. Standalone FIPS 205 SLH-DSA is hash-based and outside this result, but Magnetar's threshold/proof track is unfinished and no Magnetar-based upgrade is recommended here. |

[`Crypto.MLWE2026`](lean/Crypto/MLWE2026.lean) checks the integer arithmetic
for the directly instantiated rounded-sample construction. Theorem 11.14(b)
and Corollary 12.2 give the initial filtration query rank as secret dimension
plus public sample count plus one. Remark 23.9 gives some second-stage sampling
instances rank over the integers greater than `n^(52 * r^2)` within its stated
algorithm, where `n` is ring degree and `r` is the filtration query rank. At
degree 256 this bound is greater than `2^59904` for Pulsar-65 and `2^106496`
for Corona and Pulsar-87. The same calculation reproduces Paper 1 §12.5's
`2^10400` for ML-KEM-512. That value is a lattice dimension, not a
quantum-operation count. CIRG separately discusses quantum-operation cost for
the NIST standards, not Corona.
The Lean proof also follows the formalization's prefix list encoding.
An explicit sample contains at least one encoded bit per coordinate. The
specified second-stage sample therefore exceeds a budget of `2^59898`
64-bit words for Pulsar-65 and `2^106490` words for Corona. This bounds
the explicit representation of that sample. Gate cost, optimized variants,
and the schemes' concrete security levels require separate analysis.

[`Crypto.MLWE2026Modulus`](lean/Crypto/MLWE2026Modulus.lean) proves
a necessary condition for Theorem C at degree 256. The modulus must
exceed `2^24 = 16777216`, even with the smallest allowed weight and
ideal-count factor. The proof uses `10(ln 256 + 2) > 64` and the
inequality `dm / (d+m) ≤ (d+m)/4`. All three Pulsar modes use the FIPS
204 modulus 8380417, so direct application fails this hypothesis.
Corona’s modulus exceeds that necessary floor. The resource bound above
covers the explicit sampler representation if the cited call is reached.

At fixed module rank, the reported quantum time has the form
`2^O((log n)^2)` up to polynomial input factors. For an illustrative
fixed leading coefficient `C`, doubling degree from 256 to 512 increases
the exponent `C (log₂ n)^2` by `17C`. This illustrates the asymptotic
form. It supplies no calibrated cost for either degree. ML-DSA keeps
degree 256 and varies matrix dimensions across its standard parameter sets.

[Anthropic Paper 1](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf) · [CIRG assessment](https://cirg.org/statements/1/) · [NIST SLH-DSA](https://csrc.nist.gov/pubs/fips/205/final)

### Abstract policy-upgrade model — not Magnetar readiness evidence

[`Quasar.CapabilityUpgrade`](lean/Quasar/CapabilityUpgrade.lean) checks only an
abstract epoch/policy-list model: a fresh policy ID activates at an epoch,
previous checks are retained, and the illustrative Strict Quasar to Polaris
Max rule requires the `magnetar` constructor after activation. It proves
nothing about Magnetar's implementation, threshold security, or production
readiness. Magnetar's own `PROOF-CLAIMS.md` reports no mechanized threshold
proof, research-only THBS-SE, robust dealerless DKG not delivered, and open
external-audit and cross-implementation checks. No Polaris Max deployment or
upgrade is recommended by this assessment.

## Top-level standalone artifacts

| Document | Source | PDF |
|---|---|---|
| Module-LWE quantum-algorithm assessment | `module-lwe-2026-assessment.tex` | `module-lwe-2026-assessment.pdf` |
| Strict-PQ-finality without BLS | `pq-finality-no-bls.tex` | `pq-finality-no-bls.pdf` |
| Quasar certificate soundness | `quasar-cert-soundness.tex` | `quasar-cert-soundness.pdf` |
| Bootstrap recovery liveness + finality safety, incl. caught-up-by-acceptance (LP-304, layers 1–8) | `bootstrap-recovery-liveness-safety.tex` | `bootstrap-recovery-liveness-safety.pdf` |

## LaTeX proof bundles (by topic)

### `pulsar/` — Pulsar threshold ML-DSA (9 documents)

| File | Property |
|---|---|
| `pulsar/activation-safety.tex` | Activation-certificate circuit-breaker correctness |
| `pulsar/dkg-soundness.tex` | DKG soundness (Pedersen-VSS over R_q) |
| `pulsar/grouped-sortition.tex` | Grouped sortition for committee selection |
| `pulsar/hash-suite-separation.tex` | SHAKE / cSHAKE / KMAC domain separation |
| `pulsar/lux-round-metastable.tex` | Lux-round metastability under partial synchrony |
| `pulsar/output-interchangeability.tex` | Byte-equality with FIPS 204 single-party Sign |
| `pulsar/reshare-preservation.tex` | Public-key preservation across resharing |
| `pulsar/scaling.tex` | Per-party cost scaling with committee size |
| `pulsar/unforgeability.tex` | EUF-CMA reduction (high-level) |

The mechanized form (Lean + EasyCrypt) of these claims lives in
`lean/Crypto/Pulsar/` and in `~/work/lux/pulsar/proofs/easycrypt/`.
See `~/work/lux/pulsar/proofs/lean-easycrypt-bridge.md` for the
correspondence map.

### `quasar/` — Quasar consensus (3 documents)

| File | Property |
|---|---|
| `quasar/horizon-soundness.tex` | Horizon finality soundness across DAG |
| `quasar/l1-l2-covalidation.tex` | L1 / L2 co-validation invariants |
| `quasar/warp-pq-soundness.tex` | Warp PQ-messaging soundness |

### `fhe/` — Threshold FHE (5 documents)

| File | Property |
|---|---|
| `fhe/correctness.tex` | TFHE bootstrapping correctness |
| `fhe/dual-runtime-equivalence.tex` | CPU == GPU equivalence on FHE primitives |
| `fhe/nebula-binding.tex` | Nebula chain binding for FHE ciphertexts |
| `fhe/parameter-security.tex` | Parameter selection ↔ NIST cat 3/5 |
| `fhe/threshold-custody.tex` | t-of-n custody of the M-Chain threshold-FHE lane |

### `lss/` — Linear Shamir's Secret Sharing (3 documents)

| File | Property |
|---|---|
| `lss/adapter-contract.tex` | LSS adapter contract for threshold kernels |
| `lss/lifecycle-safety.tex` | Generation / rotation safety |
| `lss/rollback-safety.tex` | RollbackManager invariants |

### `strict-e2e-pq/` — Strict E2E post-quantum profile (1 document)

| File | Property |
|---|---|
| `strict-e2e-pq/strict-e2e-pq-soundness.tex` | End-to-end PQ profile soundness |

### `definitions/` — Shared definitions (3 documents)

| File | Content |
|---|---|
| `definitions/algorithms.tex` | Algorithm definitions used across bundles |
| `definitions/finality-definitions.tex` | Finality predicates |
| `definitions/transcript-binding.tex` | Transcript-binding lemmas |

## Lean 4 (`lean/`)

104 Lean files across 16 top-level subdirectories. Build with
`cd lean && lake build`. The detailed per-subdirectory file list lives
in `README.md`; this section catalogues the directories.

| Subdir | Topic |
|---|---|
| `Bridge/` | Cross-chain bridge invariants |
| `Build/` | Build-system shared lemmas |
| `Compliance/` | Compliance / KYC / sanctions checks |
| `Compute/` | Compute pricing / metering |
| `Consensus/` | Safety, liveness, BFT, Finality, Quasar (11 files) |
| `Crypto/` | Algorithm-level theorems (see below) |
| `DeFi/` | AMM, lending, staking invariants |
| `GPU/` | GPU dispatch correctness |
| `Network/` | Networking-layer invariants |
| `Protocol/` | Protocol-layer invariants (10 files) |
| `Quasar/` | Quasar Consensus (PQ-finality theorem) |
| `Storage/` | Storage-layer invariants |
| `StrictE2EPQ/` | Coverage + Profile theorems |
| `Trust/` | Trust-anchor invariants |
| `Vault/` | Custody-vault invariants |
| `Warp/` | Warp PQ messaging |

### `lean/Crypto/` — algorithm-level proofs

Top-level cryptographic primitives (one `.lean` per algorithm):

```
Age, BLS, Corona, DEKDerivation, FROST, HashChainIntegrity,
HQC, HSM, Hybrid, Magnetar, MLDSA, MLKEM, NonCustodial,
SLHDSA, Threshold_Lagrange, ThresholdDecrypt, VerkleTree, ZKSignature
```

Subdirectories:

| Subdir | Files |
|---|---|
| `Crypto/FHE/` | `CKKS.lean`, `TFHE.lean` |
| `Crypto/Precompile/` | 17 files — AES256GCM, BabyJubjub, BLAKE3, BLS12381, ChaCha20Poly1305, Curve25519, ECIES, Ed25519, HPKE, KZG4844, Pasta, Pedersen, Poseidon2, Secp256r1, SR25519, X25519, XWing |
| `Crypto/Pulsar/` | `OutputInterchange.lean`, `Shamir.lean`, `Unforgeability.lean`, `dkg2.lean` |
| `Crypto/Threshold/` | `CGGMP21.lean`, `Composition.lean`, `LSS.lean`, `Reshare.lean` |

## TLA+ (`tla/`) — 24 specifications

State-space model checking for DeFi + DAG + cross-chain protocols.
Includes `AMM.tla`, `CrossChainSwap.tla`, `DAGEVM.tla`, `DAGZChain.tla`,
`ExplorerReplication.tla`, `Governance.tla`, `LiquidStaking.tla`, plus
each spec's `MC_*.tla` + `.cfg` model-checking harness.

Run: `cd tla && tlc MC_<Spec>.tla -config MC_<Spec>.cfg`

## Tamarin (`tamarin/`) — 6 protocol models

Symbolic-protocol analysis (Dolev-Yao):

| File | Protocol |
|---|---|
| `tamarin/FROSTThreshold.spthy` | FROST threshold-Schnorr |
| `tamarin/MPCBridge.spthy` | MPC-based bridge handshake |
| `tamarin/pq_encryption.spthy` | PQ encryption envelope |
| `tamarin/QuasarConsensus.spthy` | Quasar consensus envelope |
| `tamarin/RNSHybridHandshake.spthy` | RNS hybrid TLS handshake |
| `tamarin/ZKVerification.spthy` | ZK proof verification protocol |

Run: `cd tamarin && tamarin-prover <File>.spthy`

## Halmos (`halmos/`) — 10 Solidity symbolic-execution suites

Bounded symbolic execution against Solidity contracts:
`AMMInvariant`, `HalmosAMM`, `HalmosBridge`, `HalmosE2E`,
`HalmosLiquidLUX`, `HalmosMarkets`, `HalmosYieldVault`,
`LiquidSolvency`, `MarketsSolvency`. Run via
`pip install halmos && halmos --contract <Name>`.

## Go property tests (`property/`) — 5 suites

| File | Property |
|---|---|
| `property/ceremony_test.go` | DKG ceremony correctness under churn |
| `property/defi_test.go` | DeFi protocol invariants |
| `property/fhe_noise_test.go` | FHE noise-growth bounds |
| `property/quasar_test.go` | Quasar consensus invariants |
| `property/replication_test.go` | Replication-layer invariants |
| `property/strict_pq_test.go` | Strict-PQ profile invariants |

Run: `cd property && GOWORK=off go test ./...`

## External proof homes

Not every proof artifact lives in this repo. Each PQ primitive keeps
its own self-contained EasyCrypt theories, Jasmin sources, and proof
artifacts in its canonical repo (post 2026-05-18 consolidation: the
pulsar-mptc submission framework was merged into lux.network/pulsar):

| Primitive | Repo | EC + Jasmin location |
|---|---|---|
| **Pulsar** (M-LWE) | `lux.network/pulsar` | `proofs/easycrypt/` + `jasmin/` + `proofs/lean-easycrypt-bridge.md` |
| **Corona** (M-LWE, Ringtail fork) | `lux.network/corona` | `proofs/easycrypt/` + `jasmin/` (in flight) |
| **Magnetar** (SLH-DSA) | `lux.network/magnetar` | `proofs/easycrypt/` + `jasmin/` (in flight) |
| **P3Q** (EVM precompile) | `lux.network/precompile/p3q` | `proofs/easycrypt/` + `jasmin/` (in flight) |
| **FROST / CGGMP21 / BLS-threshold** | `lux.network/threshold/protocols/{frost,cmp,bls}/` | `proofs/easycrypt/` + `jasmin/` (in flight) |
| **TFHE** | `lux.network/fhe` | `proofs/easycrypt/` + `jasmin/` (in flight) |
| **ML-KEM** | `lux.network/crypto/mlkem` | `proofs/easycrypt/` + `jasmin/` (in flight) |

Each per-repo `scripts/check-high-assurance.sh` orchestrates the EC +
Lean bridge + Jasmin CT gates for that primitive.

## Cross-references

- `~/work/lux/papers/INDEX.md` — full paper catalogue.
- `~/work/lux/lps/CRYPTO-CANONICAL.md` — canonical crypto wiring.
- `~/work/lux/quasar/PROFILES.md` + `quasar/PRIMITIVES.md` — Quasar
  cert profile registry and primitive pin map (the supermassive
  black hole at the center of the Lux PQ-finality universe).
- `~/work/lux/lps/HANZO-CRYPTO-SUITE.md` — full Lux crypto inventory
  across all categories.

---

**Document metadata**

- Name: `INDEX.md`
- Regenerated: 2026-11-30
- Run `ls -1` from this directory to verify file lists against this catalogue.
