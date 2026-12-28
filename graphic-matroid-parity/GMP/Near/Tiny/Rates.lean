import GMP.Near.Tiny.Service
import GMP.Near.Catalog.Extent

/-!
# Uniform rates for installing and querying the tiny catalog
-/

namespace GMP.Near.Tiny

structure Rates where
  setup : ℕ
  exponent : ℕ
  degree : ℕ
  masks : ℕ
  credit : ℕ
  fee : ℕ

variable {E : Type} {k : ℕ} {rev : Bool} {a : Bins.Access E} {g : Bins.Gate E}

structure Bounds (k : ℕ) (rev : Bool) (a : Bins.Access E) (g : Bins.Gate E) (r : Rates) :
    Prop where
  setup : ∀ s d y z, Bins.Stock z →
    Bins.Records y (Bins.file z) → (∃ h, Layout y.1.1 y.1.2.size h d.1) →
    y.2.1 ≤ 2^(s*k) →
    let v := Tiny.setup k (seed s d y.1.1 z)
    Stored k y z d v.1.1 ∧ (∀ {E : Type} (S : Bins.Snapshot E), Stable d v.1.1 S v.1) ∧
      v.2 ≤ r.setup*budget d s r.exponent r.degree z
  install : ∀ y z d x c U S P e v,
    Stored k y z d x → Stable d x S v → Short.Ordered U z c → U.width ≤ d.2 →
    U.Tests (Bins.file z) S g P → S.valid e →
    let w := Tiny.install k g (((e,c),U.copies),v)
    Present d x w.1.1 ∧ Certified k y z c U w.1.1 ∧
    (∀ C F cols, (side S w.1.1 cols C F).valid w.1) ∧
    w.2 ≤ r.masks * rebuilding d (Bins.owners (Bins.file z)) U.copies P
  queries : Responds k rev a r.credit r.fee

theorem uniform_bounds (k : ℕ) (rev : Bool) (a : Bins.Access E) (g : Bins.Gate E) :
    ∃ r, Bounds k rev a g r := by
  obtain ⟨A,u,v,h⟩ := setup_spec k
  obtain ⟨M,b⟩ := install_spec k g
  obtain ⟨C,F,q⟩ := one_spec k rev a
  exact ⟨⟨A,u,v,M,C,F⟩,h,b,q⟩

def openingCost (r : Rates) (d : Shape) (s : ℕ) (z : Bins.Depot) :=
  r.setup*budget d s r.exponent r.degree z + r.credit*(2*Bins.length z)

def statePrice (r : Rates) (d : Shape) (z : Bins.Depot) (U : Short.Menu) (P : ℕ) :=
  r.masks * rebuilding d (Bins.owners (Bins.file z)) U.copies P

variable {r : Rates} {y : Bins.Feed} {z : Bins.Depot} {x : Kit}
    {s : ℕ} {d : Shape} {S : Bins.Snapshot E} {U : Short.Menu} {P : ℕ}

theorem Bounds.loaded (h : Bounds k rev a g r) (stock : Bins.Stock z)
    (records : Bins.Records y (Bins.file z)) (layout : ∃ h, Layout y.1.1 y.1.2.size h d.1)
    (cap : y.2.1 ≤ 2^(s*k)) :
    ∃ x, Stored k y z d x ∧ Catalog.Loaded (catalog k rev a g) (s,d) y.1.1 z
      (ledger k y z d x r.credit r.fee) (openingCost r d s z) := by
  obtain ⟨data,valid,time⟩ := h.setup s d y z stock records layout cap
  exact ⟨_,data,fun _ => valid _,Nat.add_le_add time (data.charge_le _ _)⟩

theorem Bounds.begin (h : Bounds k rev a g r) (stored : Stored k y z d x)
    (test : U.Tests (Bins.file z) S g P) (le : U.width ≤ d.2) (c : Bins.Cuts) :
    Catalog.StartLaw (catalog k rev a g) (ledger k y z d x r.credit r.fee) z S U c
      (statePrice r d z U P) := by
  intro e t c' valid ok ordered _
  obtain ⟨present,certified,_,time⟩ := h.install _ _ _ _ _ _ _ _ _ _ stored ok ordered le test valid
  refine ⟨⟨present,certified,ok⟩,?_⟩
  exact (Nat.add_le_add_right time (charge d x r.credit t) |>.trans_eq (Nat.add_comm ..))

end GMP.Near.Tiny
