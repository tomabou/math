import WLMI.NumberHeight.Steps

/-! # Clearing all field entries in a fixed record or table -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}
set_option linter.unusedSectionVars false

def Contains (K : Type) (N : ℕ) : (Y : Ty) → Y.val K N → K → Prop
  | .field,x,y => y = x
  | .pair U V,z,y => Contains K N U z.1 y ∨ Contains K N V z.2 y
  | .tab U,z,y => ∃ i, Contains K N U (z i) y
  | .real,_,_ | .bit,_,_ | .nat,_,_ => False

def mass (i : ℕ) : Ty → ℕ
  | .pair U V => mass i U + mass i V + 1
  | .tab U => i * (mass i U + 1)
  | .field | .bit | .real | .nat => 1

theorem mass_poly (U : Ty) : Poly (fun i => mass i U) := by
  induction U with
  | pair _ _ g h => exact (g.add h).add (.const 1)
  | tab _ g => exact ThreadBits.Poly.id.mul (g.add (.const 1))
  | _ => exact ThreadBits.Poly.const 1

theorem void {P : K → Prop} (e : ∀ x, ¬ P x) : Joint g P i :=
  ⟨1,one_ne_zero,g.mono (Nat.zero_le _) g.one,fun x hx => (e x hx).elim⟩

theorem all_entries {U : Type} [Fintype U] {P : U → K → Prop}
    (u : ∀ z, Joint g (P z) b) :
    Joint g (fun x => ∃ z, P z x) (Fintype.card U * (b+g.loss)) := by
  classical
  suffices v : ∀ t : Finset U, Joint g (fun x => ∃ z ∈ t, P z x) (t.card*(b+g.loss)) by
    simpa using v Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact void (by simp)
  | @insert z t e ih =>
    rw [Finset.card_insert_of_notMem e,Nat.succ_mul,← Nat.add_assoc]
    apply (ih.both (u z)).sub
    rintro x ⟨w,hw,hp⟩
    rcases Finset.mem_insert.mp hw with he|he
    · subst w; exact .inr hp
    · exact .inl ⟨w,he,hp⟩

theorem Fits.clear {x : X.val K N} (hx : Fits g N b X x) (e : N ≤ i) (v : g.loss ≤ i) :
    Joint g (Contains K N X x) (mass i X * (b+i)) := by
  induction X with
  | nat | real | bit => exact void (by intro; rw [Contains]; simp)
  | field =>
    rw [mass,Nat.one_mul]
    exact Size.mono hx (Nat.le_add_right ..)
  | pair U V hr hs =>
    rw [Fits] at hx
    rw [mass,Nat.succ_mul,Nat.add_mul]
    exact ((hr hx.1).both (hs hx.2)).mono (Nat.add_le_add_left (v.trans (Nat.le_add_left ..)) _)
  | tab X ih =>
    have a := all_entries (U:=Fin N) (fun t => ih (hx t))
    rw [Fintype.card_fin] at a
    rw [mass,Nat.mul_assoc,Nat.succ_mul]
    exact a.mono (Nat.mul_le_mul e (Nat.add_le_add_left (v.trans (Nat.le_add_left ..)) _))

structure Stored (g : Gauge K) (N b : ℕ) (Y : Ty) (x : Y.val K N) : Prop where
  fits : Fits g N b Y x
  all : Joint g (Contains K N Y x) b

def cap (X : Ty) (i b : ℕ) := b + mass i X * (b+i)

theorem cap_poly {f : ℕ → ℕ} (X : Ty) (hf : Poly f) : Poly (fun i => cap X i (f i)) :=
  hf.add ((mass_poly X).mul (hf.add .id))

theorem Fits.store {x : X.val K N} (hx : Fits g N b X x) (u : Limits g s w i) :
    Stored g N (cap X i b) X x :=
  ⟨hx.mono (Nat.le_add_right ..),(hx.clear u.bound u.loss).mono (Nat.le_add_left ..)⟩

theorem Stored.mono {x : X.val K N} (hx : Stored g N i X x) (e : i ≤ j) :
    Stored g N j X x := ⟨hx.fits.mono e,hx.all.mono e⟩

theorem field {x : K} (hx : Size g i x) : Stored g N i .field x := ⟨hx,hx⟩

theorem natural {x : ℕ} (hx : x ≤ 2^i) : Stored g N i .nat x :=
  ⟨hx,void (by intro; rw [Contains]; simp)⟩

end WLMI.NumberHeight
