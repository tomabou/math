import NR15.Mast.Measured

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mast

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
variable {κ : Replace.Packet F} {xs ys : List (Slip F (Fin n))}

variable {N M H D : ℕ}
set_option maxHeartbeats 1700000 in
theorem height (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T)
    (o : Aux.tall N M H D z.1.1.1.1.1 (start z 0)) (p₀ : 0 < N) :
    let y := operand (sheet r p z v l u x)
    Stature y.2.width (Bands.colors y.2.width y.1) (2*(H+1)) D y.2.1 := by
  obtain ⟨τ,h,_⟩ := normalized_license a₀ c e
  apply Stature.bounded
  apply Stature.normalized _ h.2.2.2.1
  change Stature z.1.1.1.1.1 (Bands.colors z.1.1.1.1.1 x.1.2.1)
    (2*(H+1)) D (initialArchive z)
  have a := Rounds.key_sound a₀.ready b₀
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N₀,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N₀ = n := k.length.symm.trans h.filed.length
  subst N₀
  rw [h.filed.length] at a o ⊢
  exact measured h k a o p₀ (Contact.parity h.filed m)

theorem positive (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b : 0 < p) : 0 < z.1.1.1.1.1 := by
  obtain ⟨n,τ,C,s,h,_⟩ := a₀.shared
  rw [h.filed.length]
  exact Fin.pos ((layout τ).leg (⟨0,b⟩,false))


end NR15.Mast
