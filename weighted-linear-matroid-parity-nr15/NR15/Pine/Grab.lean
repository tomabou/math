import NR15.Pine.Pure

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}

open NR53.Wedge.Spin.Fold NR53.Branched.Reduce
variable {ys zs : List (Slip F (Fin n))} {c : Slip F (Fin n)}

def grab (i : Fin n) : List (Slip F (Fin n)) → List (Entry F)
  | [] => []
  | c :: ys => if i ∈ c.domain then
      (c.center.val,c.width.toNat,c.values i - if i.val = c.center.val then 1 else 0) :: grab i ys
      else grab i ys

theorem filtered (r : Read (orderTag n f) 0 ys) (b : Shield n f Z ys.length)
    (d : Calm μ Z) (z : i ∈ Z) :
    code f i.val ys.length = grab i (ys.filter (keep μ)) := by
  induction ys with
  | nil => rfl
  | cons c ys ih =>
    rw [Read,Nat.zero_add,has_note] at r
    have v := ih r.2 (b.drop (Nat.le_succ _))
    have q : Old.area n f ys.length = c.domain := Set.ext r.1.2.area
    rw [List.length_cons,List.filter_cons]
    by_cases l : i ∈ Old.area n f ys.length
    · have u := d.sub (b.sub _ (Nat.lt_succ_self _) i z l)
      have y : keep μ c = true := decide_eq_true (q ▸ u : Calm μ c.domain)
      have e : (f.2.1.2 ys.length).1 = c.center.val := r.1.2.pin
      have m : (f.2.1.2 ys.length).2.2.2.1 = c.width := r.1.2.time
      have t : f.2.2 ys.length i.val = c.values i := r.1.2.row _
      rw [at_head l,ite_eq_left y,grab,ite_eq_left (q ▸ l : i ∈ c.domain),v,item]
      simp only [e,m,t]
    rw [Cedar.skipped l,v]
    split
    · rw [grab,ite_eq_right (q ▸ l : i ∉ c.domain)]
    rfl

theorem cut_at (d : k < ys.length) :
    ∃ as c bs, ys = as ++ c :: bs ∧ bs.length = k := by
  induction ys with
  | nil => simp at d
  | cons c ys ih =>
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|d
    · exact ⟨[],c,ys,rfl,rfl⟩
    obtain ⟨us,b,bs,rfl,e⟩ := ih d
    exact ⟨c::us,b,bs,rfl,e⟩

theorem counterpart (v : ys.filter (keep μ) = zs.filter (keep μ))
    (g₀ : Stack n g zs) (d : k < g.1) (x₀ : Calm μ (Old.area n g k)) :
    ∃ as bs cs ds c, ys = as ++ c :: bs ∧ zs = cs ++ c :: ds ∧ ds.length = k ∧
      bs.filter (keep μ) = ds.filter (keep μ) := by
  obtain ⟨cs,c,ds,rfl,rfl⟩ := cut_at (d.trans_eq g₀.1)
  have p := (read_append.mp g₀.2).2
  rw [Read,Nat.zero_add,has_note] at p
  have q : Old.area n g ds.length = c.domain := Set.ext p.1.2.area
  have y : keep μ c = true := decide_eq_true (q ▸ x₀ : Calm μ c.domain)
  rw [List.filter_append,List.filter_cons,ite_eq_left y] at v
  obtain ⟨a,b,rfl,_,q'⟩ := List.filter_eq_append_iff.mp v
  obtain ⟨as,bs,rfl,_,_,g⟩ := List.filter_eq_cons_iff.mp q'
  exact ⟨a ++ as,bs,cs,ds,c,(List.append_assoc ..).symm,rfl,rfl,g⟩

theorem compare (s : Shape n f) (s' : Shape n g)
    (r : Stack n f ys) (r' : Stack n g zs) (v : ys.filter (keep μ) = zs.filter (keep μ))
    (d : k < g.1) (z : Calm μ (Old.area n g k)) :
    ∃ l < f.1, PairedRow n g f k l ∧ Echo n g f (Old.area n g k) k l := by
  obtain ⟨as,bs,cs,ds,c,rfl,rfl,rfl,e⟩ := counterpart v r' d z
  have p := (read_append.mp r.2).2
  have q := (read_append.mp r'.2).2
  rw [Read,Nat.zero_add,has_note] at p q
  have t : Old.area n g ds.length = c.domain := Set.ext q.1.2.area
  have u : Old.area n f bs.length = c.domain := Set.ext p.1.2.area
  have a := t.trans u.symm
  refine ⟨_,p.1.1,⟨a,fun i _ => ?_⟩,?_⟩
  · have pin : (g.2.1.2 ds.length).1 = (f.2.1.2 bs.length).1 := q.1.2.pin.trans p.1.2.pin.symm
    have len : (g.2.1.2 ds.length).2.2.2.1 = (f.2.1.2 bs.length).2.2.2.1 :=
      q.1.2.time.trans p.1.2.time.symm
    have w : g.2.2 ds.length i.val = f.2.2 bs.length i.val :=
      (q.1.2.row i).trans (p.1.2.row i).symm
    simp only [item,pin,len,w]
  intro i y
  have b := s.shield p.1.1
  rw [← a] at b
  rw [filtered p.2 b z y,filtered q.2 (s'.shield d) z y,e]


end NR15.Pine
