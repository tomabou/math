import NR53.TieLabMates

/-! Count the two signed physical legs of each original pair with a single indicator. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open scoped Classical
open Wedge.Spin.ByOwner

theorem same_end (u : Aligned a α) (d : Spin.Built m₀ α π q s P₀ A₀) (j : Fin p)
    (k : Fin n) :
    α.together k (a.leg (j,false)) ↔ α.together k (a.leg (j,true)) := by
  have v : a.leg (j,false) ∈ a.order {j} := a.real.mpr ⟨j,mem_singleton_self j,false,rfl⟩
  obtain ⟨i,_,hi,b,t⟩ := mate d (u.closed {j}) (u.real _ _ v) v
  obtain ⟨o,ho,l,rfl⟩ := a.real.mp hi
  rw [mem_singleton] at ho
  subst o
  cases l
  · exact (b rfl).elim
  exact t k

def amount (z : Depot F) (v : Addr) (i : ℕ) : ℤ :=
  if v.1 i < z.1.1.1.1.2 then 1 else -1

theorem amount_sign (t : Filed τ C s z) (m : Names (layout τ) v) (j : Fin p) :
    amount z v j.val = s ((layout τ).leg (j,false)) := by
  rw [amount,m.tip,← t.trace.paint]
  change _ = if Skew.Hubs.side (Front.small n z.1.1.1.1.2) ((layout τ).leg (j,false))
    then (1:ℤ) else -1
  simp only [Restart.side_eq,rowBits,decide_eq_true_eq]

theorem restricted_sum (u : Aligned a α) (d : Spin.Built m₀ α π q s P₀ A₀)
    (o : Represents z v a α) (tw : Twin a s)
    (bit : ∀ i : Fin p, amount z v i.val = s (a.leg (i,false)))
    (i : Fin p) (V : Selection p) :
    weight (localSign α s (a.leg (i,false))) (a.order V) =
      2 * ∑ j ∈ V, if label z v i.val = label z v j.val then amount z v j.val else 0 := by
  let π₀ := localSign α s (a.leg (i,false))
  let g := fun j : Fin p => if label z v i.val = label z v j.val then amount z v j.val else 0
  have e (j : Fin p) : π₀ (a.leg (j,false)) + π₀ (a.leg (j,true)) = 2 * g j := by
    simp only [π₀,g,localSign,← same_end u d j,← tw j,← o i j,bit,two_mul]
  have t (l : List (Fin p)) : weight π₀ (Spin.legs a.leg V l) =
      (l.map (fun j => if j ∈ V then 2 * g j else 0)).sum := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      by_cases b : j ∈ V
      · rw [Spin.legs,ite_eq_left b,weight_cons,weight_cons,← add_assoc,e,ih,
          List.map_cons,List.sum_cons,ite_eq_left b]
      · simp [Spin.legs,b,ih]
  change weight π₀ _ = 2 * ∑ j ∈ V, g j
  rw [Layout.order,t,← List.sum_toFinset _ (nodup_toList _),toList_toFinset,← sum_filter,
    mul_sum]
  simp

/-! An arbitrary tight competitor raises the number of row pairs inside any original top part by at most one. -/
theorem root_sum (u : Archived a α q x m₀ t) (g : Holds A w L J S a d v l x)
    (o : Represents z v a α) (tw : Twin a (shades n x))
    (bit : ∀ i : Fin p, amount z v i.val = shades n x (a.leg (i,false)))
    (e : Tight A w L J S K T) (i : Fin p) :
    -1 ≤ ∑ j ∈ J ∆ K, if label z v i.val = label z v j.val then amount z v j.val else 0 := by
  obtain ⟨P₀,A₀,H₀,b,j,_,f⟩ := u.stored
  have k := b.taped.built
  have reg : Regular (Spin.corner (Spin.physical (Spin.forestForm H₀ A₀))
      (a.order (J ∆ K) ++ a.cuts T)) := by
    obtain ⟨C,side,r,y,_⟩ := g.form
    rw [f,same_board y,← Layout.used,Layout.corners]
    apply (r.test _ _ e.sub).mpr
    rw [symmDiff_symmDiff_cancel_left]
    exact e.basis
  have low (j : Fin n) : -1 ≤ shades n x j := by unfold shades signs; split <;> decide
  have h := Wedge.Spin.ByOwner.allowed k low j (u.sites.closed _)
    (Spin.legs_nodup a.pair (nodup_toList _) _) (u.sites.real _) (a.singles _).1
    (u.sites.separate _) (g.cost.zero u.other u.sites e) reg (a.leg (i,false))
  rw [restricted_sum u.sites k o tw bit] at h
  omega

set_option maxHeartbeats 1000000 in
theorem gain {d₀ : Packing.IndexStack F} (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (e : Tight A w L J S K T) (i : Fin p) :
    -1 ≤ ∑ j ∈ J ∆ K, if label z v i.val = label z v j.val then amount z v j.val else 0 := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (start z 0) x.2 := a₀.split
  rw [h.filed.length] at t
  obtain ⟨α,a,o⟩ := archive h k g.names m t
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  apply root_sum a g o tw _ e i
  rw [m.axes]
  exact amount_sign h.filed g.names

/-! Read each physical row and owner at either end of an original pair, and exclude the artificial axes. -/
section

def activePairs (z : Depot F) (v : Addr) (i : Fin p) :=
  univ.filter (fun j : Fin p => label z v i.val = label z v j.val ∧ amount z v j.val = 1)

theorem row_flag (t : Filed τ C s z) (m : Names (layout τ) v)
    (tw : Twin (layout τ) s) (i : Fin p) (b : Bool) :
    ((layout τ).leg (i,b)).val < z.1.1.1.1.2 ↔ amount z v i.val = 1 := by
  have u : amount z v i.val = s ((layout τ).leg (i,b)) := by
    rw [amount_sign t m]
    cases b
    · rfl
    exact tw i
  rw [u,← t.trace.paint]
  change _ ↔ (if Skew.Hubs.side (Front.small n z.1.1.1.1.2) ((layout τ).leg (i,b))
    then (1:ℤ) else -1) = 1
  simp only [Restart.side_eq,rowBits,decide_eq_true_eq]
  split <;> omega

theorem leg_label (t : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (u : Names (layout τ) v) (i : Fin p) (b : Bool) :
    z.1.1.1.2.1 ((layout τ).leg (i,b)).val = label z v i.val := by
  change (start z 0).1.1.1.1.2.1 ((layout τ).leg (i,b)).val = _
  rw [c.stack.root.data.hub,label_eq c u]
  obtain ⟨_,h⟩ := (t.raw c).visible
  cases b
  · rfl
  exact congrArg Fin.val (h.covers _ _ (Recording.label_pair τ (rc i))).symm

theorem in_domain (t : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (u : Names (layout τ) v) (i : Fin p) (j : Fin n)
    (d : z.1.1.1.2.1 j.val = label z v i.val) : j ∈ Set.range (layout τ).leg := by
  change (start z 0).1.1.1.1.2.1 j.val = _ at d
  rw [c.stack.root.data.hub,label_eq c u] at d
  rw [t.real_part c]
  have e := (home_iff R _ _).mp (Fin.ext d)
  rw [e]
  exact t.not_private c i

open Nested.Seats

theorem in_rows (q : Holds A w L J S a d v l x) : d ≤ n := by
  obtain ⟨C,side,t,u,k⟩ := q.form
  rw [← k]
  exact (Fintype.card_le_of_injective (fun i : {j // side j = true} => i.val)
    Subtype.val_injective).trans_eq (Fintype.card_fin n)

end

/-! The physical histogram agrees exactly with twice the number of represented row pairs in each observed part. -/
section
open Nested.Seats

theorem tally (t : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (q : Holds A w L J S (layout τ) z.1.1.1.1.2 v l x) (tw : Twin (layout τ) s)
    (i : Fin p) :
    freq z.1.1.1.2.1 z.1.1.1.1.2 (label z v i.val) =
      2 * (activePairs z v i).card := by
  let M := activePairs z v i ×ˢ (univ : Finset Bool)
  have u : M.card = 2 * (activePairs z v i).card := by
    simp [M,mul_comm]
  rw [← u]
  symm
  apply card_bij (fun j _ => ((layout τ).leg j).val)
  · intro j h
    obtain ⟨d,b⟩ := (mem_filter.mp (mem_product.mp h).1).2
    refine mem_filter.mpr ⟨mem_range.mpr ((row_flag t.filed q.names tw j.1 j.2).mpr b),?_⟩
    exact (leg_label t c q.names _ _).trans d.symm
  · intro j _ k _ h
    exact (layout τ).pair (Fin.ext h)
  intro j h
  obtain ⟨d,y⟩ := mem_filter.mp h
  have a := mem_range.mp d
  let k : Fin n := ⟨j,a.trans_le (in_rows q)⟩
  obtain ⟨⟨b,m⟩,f⟩ := in_domain t c q.names i k y
  refine ⟨(b,m),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,mem_univ _⟩,
    congrArg Fin.val f⟩
  · have r := leg_label t c q.names b m
    rw [f] at r
    exact y.symm.trans r
  · apply (row_flag t.filed q.names tw b m).mp
    rw [f]
    exact a

theorem tally_full {d₀ : Packing.IndexStack F} (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (i : Fin p) :
    (counts z.1.1.1.2.1 z.1.1.1.1.2).1 (label z v i.val) =
      2 * (activePairs z v i).card := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  rw [hist]
  exact tally h k g m.pair i

end

end NR53.Branched.Rescan.Renew
