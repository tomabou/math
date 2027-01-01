import FastLDMI.TS2.Select.Trim

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Select

open Oracle Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] [DecidableEq K] {m n k c l N C : ℕ}
    {w : Fin m → ℕ} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f y : Fin m → K}
    {X : Matrix (Fin n) (Fin m) K} {P : Front.Picks (Fin n) K m}
    {D : Finset (Fin m)} {R : Finset (Fin n)}
    {o : Axis (Fin n)} {a : Axis (Fin m)}
    {i : Fin n} {j : Fin P.length} {u b : Fin m}

variable {L : List (Fin m)} {Y : List (Fin n)} {l₀ : Fin m → Fin n}

variable {α : MM.Seed} {M : ℕ}

abbrev Worker (m : ℕ) (K : Type) := (Fin m → Fin m) → Matrix (Fin m) (Fin m) K →
  (Fin m → K) → (Fin m → ℕ) → Fin m → Pulse (Record (Fin m) K)

structure Solves (p : Worker m K) (N fee : ℕ) (permit : (Fin m → ℕ) → Prop) : Prop where
  call : ∀ {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f : Fin m → K},
    s.Total B f → ∀ w, permit w → Projection.Limit s w N → ∀ u,
    (p s.hub B f w u).Ensures (Compress.Optimal s w B f univ u) fee

variable {p : Strip.Rig (Fin n) (Labels m)} {t : Ask m n K}
    {permit : (Fin m → ℕ) → Prop} {G : ℕ}

def solve (p : Strip.Rig (Fin n) (Labels m)) (α : MM.Seed) (a : Axis (Fin m)) (N : ℕ)
    (i : Fin n) (t : Ask m n K) : Worker m K :=
  fun h B f w u => do
    let r ← Oracle.run p a t h B f w
    let Q ← Pulse.fst r
    let X ← Pulse.snd r
    trim a p.d α N i u w Q (Matrix.of X)

def payment (N c C M l T G : ℕ) := Oracle.fee c C M l T + 7+24*N+(1300+2*G)*M^2

theorem solution (v : Oracle.Valid t N c permit) (z : Strip.Limit p K M C)
    (q : Front.Fit α K m G) (a : Axis (Fin m)) (i : Fin n) :
    Solves (solve p α a N i t) N (payment N c C M p.l p.T G) permit := by
  constructor
  intro s B f h w b l u
  obtain ⟨k,g⟩ := Oracle.run_ok z v h b l.single a
  have y : m ≤ M := by
    have q := (Strip.dimension p.α).le.trans z.axes
    simp [Recursive.Labels] at q
    omega
  have x : n ≤ M := by simpa using (Strip.dimension p.δ).le.trans z.rows
  obtain ⟨e,r⟩ := trim_ok q l h k p.d a i u y x
  refine ⟨e,?_⟩
  simp only [solve,bind_time,bind_val,Pulse.fst,Pulse.snd,payment]
  omega

end Select

end
end FastLDMI.TS2
