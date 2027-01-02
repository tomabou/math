import NR15.Mast.Broad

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

open NR53.Phys
theorem read_subset {L : Set (Fin n)} (u : Read (orderTag n κ) 0 xs)
    (g : Under L xs) : ∀ k < xs.length, Reduce.Peel.zone n κ k ⊆ L := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [Read,Nat.zero_add,has_note] at u
    intro k l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|e
    · have c : Reduce.Peel.zone n κ xs.length = a.domain := Set.ext (fun i => u.1.2.area i)
      rw [c]
      exact (g _ (List.mem_cons_self ..)).2
    exact ih u.2 (fun a v => g _ (List.mem_cons_of_mem _ v)) k e

theorem retained {y : Request F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ} {b : Bool}
    {f : Ordinary.Name p S × Bool ↪ Fin n}
    (t : Locates y.1 a f) (o : Reduce.Peel.Wide n y.2.2)
    (r : Archived a α q y.2.1 b y.2.2) :
    Reduce.Peel.Wide (copy y).1.width (copy y).1.archive := by
  obtain ⟨e,g,l⟩ := t.inside y.2.1.1.2.1
  obtain ⟨τ,b,u⟩ := renamed (fun _ => 0) ∅ l
  have w := (t.maps b).includes r.sites
  obtain ⟨P,A₀,H₀,k,_⟩ := r.stored
  obtain ⟨xs,v,h,s,_⟩ := Spin.Fold.forest k (sign_odd _)
  have j : Assign (copy y).1.1 e (leafBits n y.2.1) := g
  rw [Branched.Shrink.width,j.size]
  refine Bound.Broad.reindex (j.slots (x:=(copy y).1)) ?_ o
  intro k d
  exact (read_subset s h k (by rw [v,← r.length];exact d)).trans w

set_option maxHeartbeats 2200000 in
theorem sheet_wide (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    let y := copy (sent (sheet r p z v l u x))
    Reduce.Peel.Wide y.1.width y.1.archive := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (start z 0) x.2 := a₀.split
  rw [h.filed.length] at t
  obtain ⟨α,a,_⟩ := h.archive k m t
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have b : Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
      (Restart.normalized z x) := by
    rw [Restart.normalized,h.filed.length]
    exact a.peeled g tw
  obtain ⟨β,r₀⟩ := b.2.1
  obtain ⟨q',r',_⟩ := r₀.change b.1 c e
  dsimp only
  rw [sent_eq,h.filed.length]
  let y := transition (revision n r p v l u (Restart.normalized z x).1,(Restart.normalized z x).2)
  exact retained (y:=request r p z v u y) (locates h.filed g.names c e.sub)
    (Bound.Broad.keep b.2.2.1) r'.1


end NR15.Mast
