import NR15.Root.MdSight
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}




theorem Locked.freshAt (a : Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀)
    (q : ∀ i, χ i % 2 = 1) (m : κ.Fresh o d.zone) (h : g ∈ S₀) :
    κ.Fresh (slot g - (Γ g).nodes) (Γ g).zone := by
  induction a with
  | plain => simp at h
  | freeze j e s f =>
    obtain rfl := mem_singleton.mp h
    rw [e,Nat.add_sub_cancel]
    exact m
  | merge x _ _ sep u v =>
    rcases mem_union.mp h with h|h
    · exact u (m.sub Set.subset_union_left) h
    exact v (m.next sep (x.before q).taped.span) h
  | rise _ _ _ _ _ _ _ _ _ _ _ _ u => exact u m h

theorem Locked.memberAt (a : Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀)
    (q : ∀ i, χ i % 2 = 1) (m : κ.Fresh o d.zone) (h : g ∈ S₀)
    (b : i ≤ slot g) (j : Fin n) (l : κ.zone i j) :
    slot g ≤ i+(Γ g).nodes ↔ j ∈ (Γ g).zone := by
  constructor
  · intro p
    have a₀ := a.sub h
    have g₀ := (a.layout.every h).1
    have k := a₀.kept.taped.span
    apply k.inside _ _ _ _ l
    · omega
    rw [Upper.nodes]
    omega
  exact fun t => le_of_not_gt fun p => a.freshAt q m h i (by omega) j t l

namespace Cut
namespace Lens

variable {z : Lens F} {I : Finset ℕ} {j t : ℕ} {r : Size} {a : Fin n}
local notation "κ₀" => (orderTag n (tape z))

def dark (z : Lens F) (v : Mem ℕ) (i : ℕ) :=
  decide (i ≤ v (z.pivot i)) && decide (v (z.pivot i) < z.depth)

theorem Ready.dark_iff (y : Ready z r c d I θ π τ Q A₀) (p : i < z.depth) :
    z.dark (cover z r) i = true ↔ HiddenAt (tree d I) (position I) univ i := by
  have w := y.tape.taped.span
  obtain ⟨a,e,m⟩ := w.active i (Nat.zero_le _) (by simpa only [zero_add,y.depth] using p)
  change z.pivot i = a.val at e
  let : NeZero n := ⟨Nat.ne_zero_of_lt a.isLt⟩
  obtain ⟨_,u⟩ := y.freeze.canonical.lock y.tape y.odd
  have f : (κ₀).Fresh 0 d.zone := fun _ h => False.elim ((Nat.not_lt_zero _) h)
  simp only [dark,e,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨b,c⟩
    have h := (y.pair a).resolve_left c.ne
    let g : vertices I := ⟨_,h⟩
    exact ⟨g,mem_univ _,b,(u.memberAt y.odd f (mem_univ g) b _ m).mpr ((y.hit h a).mp rfl)⟩
  rintro ⟨g,t,b,s⟩
  have t := (u.memberAt y.odd f t b _ m).mp s
  rw [(y.hit g.property a).mpr t]
  exact ⟨b,y.queries.narrow _ g.property⟩

def rank (b : Mem Bool) (i : ℕ) := (enumerate b i).1

theorem rank_no (b : Mem Bool) (i : ℕ) (h : b i ≠ true) : rank b (i+1) = rank b i := by
  change (if b i then pushId i (enumerate b i) else enumerate b i).1 = _
  rw [if_neg h]; rfl

theorem rank_yes (b : Mem Bool) (i : ℕ) (h : b i = true) :
    rank b (i+1) = rank b i + 1 := by
  change (if b i then pushId i (enumerate b i) else enumerate b i).1 = _
  rw [if_pos h]; rfl

theorem saved_at {b : Mem Bool} (p : i < t) (h : b i = true) :
    rank b i < rank b t ∧ (enumerate b t).2 (rank b i) = i := by
  induction t with
  | zero => omega
  | succ j ih =>
    change rank b i < rank b (j+1) ∧
      (if b j then pushId j (enumerate b j) else enumerate b j).2 (rank b i) = i
    rcases (Nat.le_of_lt_succ p).eq_or_lt with e|e
    · subst j
      rw [rank_yes b i h,if_pos h]
      exact ⟨by omega,store_same _ _ _⟩
    obtain ⟨u,v⟩ := ih e
    split
    · rename_i k
      rw [rank_yes b j k]
      exact ⟨u.trans (Nat.lt_succ_self _),(store_other _ _ u.ne).trans v⟩
    rename_i k
    rw [rank_no b j k]
    exact ⟨u,v⟩

def trim (z : Lens F) (b : Mem Bool) : Replace.Packet F :=
  let m := enumerate b z.depth
  (m.1,(z.width,tab (0,(fun _ => 0),0,0,fun _ => false)
    m.1 (fun i => z.tape.2.1.2 (m.2 i))),
    tab (fun _ => 0) m.1 (fun i => z.tape.2.2 (m.2 i)))

theorem trim_copy {b : Mem Bool} (p : i < z.depth) (h : b i = true) :
    CopyAt κ₀ (orderTag n (z.trim b)) i (rank b i) := by
  obtain ⟨l,e⟩ := saved_at p h
  have m : (orderTag n (z.trim b)).flags (rank b i) = (κ₀).flags i := by
    simp only [Archive.flags,orderTag,boundPacket,trim,tab,
      if_pos (show rank b i < (enumerate b z.depth).1 from l),e]
  have c : (orderTag n (z.trim b)).col (rank b i) = (κ₀).col i := by
    funext a
    change rectangle (rank b z.depth) n (z.trim b).2.2 (rank b i) a.val =
      rectangle z.depth n z.tape.2.2 i a.val
    rw [rectangle_in _ l a.isLt,rectangle_in _ p a.isLt]
    simp only [trim,tab,if_pos (show rank b i < (enumerate b z.depth).1 from l),e]
  intro L π p χ l j v U a
  refine ⟨by exact (saved_at (i:=i) (t:=z.depth) (b:=b) (by exact a.valid) h).1,?_,?_,?_,?_,?_⟩
  · intro k
    rw [Archive.zone,m]; exact a.area k
  · rw [m]; exact a.time
  · rw [m]; exact a.base
  · rw [m]; exact a.pin
  rw [c]; exact a.row

abbrev kept (z : Lens F) (r : Size) := fun i => !z.dark (cover z r) i
abbrev rest (z : Lens F) (r : Size) := z.dark (cover z r)
abbrev activeTape (z : Lens F) (r : Size) := z.trim (z.kept r)
abbrev coldTape (z : Lens F) (r : Size) := z.trim (z.rest r)

theorem Ready.walk (y : Ready z r c d I θ π τ Q A₀) :
    Walk κ₀ (orderTag n (z.activeTape r)) (tree d I) (position I) univ 0 d.nodes
      (rank (z.kept r)) := by
  intro i _ t
  have p : i < z.depth := by rw [y.depth]; simpa only [zero_add] using t
  rw [← y.dark_iff p]
  cases h : z.dark (cover z r) i
  · have k : z.kept r i := by simp [kept,h]
    exact .inr ⟨by decide,rank_yes _ _ k,trim_copy p k⟩
  exact .inl ⟨rfl,rank_no _ _ (by simp [kept,h])⟩

theorem Ready.cold (y : Ready z r c d I θ π τ Q A₀) :
    Cold κ₀ (orderTag n (z.coldTape r)) (tree d I) (position I) univ 0 d.nodes
      (rank (z.rest r)) := by
  intro i _ t
  have p : i < z.depth := by rw [y.depth]; simpa only [zero_add] using t
  rw [← y.dark_iff p]
  cases h : z.dark (cover z r) i
  · exact .inl ⟨by decide,rank_no _ _ (by simp [rest,h])⟩
  exact .inr ⟨rfl,rank_yes _ _ h,trim_copy p h⟩

theorem Ready.length (y : Ready z r c d I θ π τ Q A₀) :
    (z.activeTape r).1 = c.nodes := by
  have m := y.freeze.canonical.offset y.walk
  change rank (z.kept r) z.depth = c.nodes
  simpa only [zero_add,show rank (z.kept r) 0 = 0 by rfl,← y.depth] using m

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
