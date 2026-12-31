import Rank2.Internal.Checks

/-! An address list retains its ambient type while the actual call
is selected by its length. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial Bundle
open Rank2.Prime (Edge Silent clean)

abbrev ListW (m : ℕ) := Packing.Output m
abbrev Directory (m : ℕ) := ℕ × (Fin m → Fin m)
abbrev Desk (d m : ℕ) := Both (Docket d m) (ListW m)

variable {K : Type} [Field K] [DecidableEq K] {m n d w h : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P : ℕ[X]} {q : Atom d n}
    {σ : Fin n → Fin m} {r : Directory m}

structure Setup (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (a : Left m K) (C : Mid m K) (b : Right m K) : Prop where
  low : Low g h (Docket d m) (Docket.data z a C b)
  bound : 2 ≤ h
  inj : Function.Injective z
  pairwise : Local a C b (Support.all m)
  active : Active a b (Support.all m)

theorem setup (hi : Admissible g h z a C b) : Setup g h z a C b :=
  ⟨(Docket.open_ok hi.low hi.bound).low,hi.bound,hi.symbols,hi.pairwise,hi.active⟩

theorem Setup.valid (hi : Setup g h z a C b) :
    Docket.Valid g h .arg (Docket.data z a C b) z a C b :=
  ⟨Peek.arg ..,hi.low,hi.inj⟩

structure Lists (r : Directory m) (σ : Fin n → Fin m) : Prop where
  le : n ≤ m
  count : r.1 = n
  slots : ∀ i, r.2 (i.castLE le) = σ i

omit [DecidableEq K] in
theorem low_list (g : Gauge K) (r : Directory m) : Low g 0 (ListW m) r :=
  ⟨trivial,low_track g r.2⟩

def desk (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K) (r : Directory m) :
    Desk d m K := (Docket.data z a C b,r)

def inputAddr (d : ℕ) (hn : n ≤ m) (i : Fin n) : SiteAddr (Desk d m) m :=
  .atIdx (.seq .snd .snd) (i.castLE hn)

def outputAddr (d : ℕ) (hn : n ≤ m) (i : Fin n) : SiteAddr (Both (Desk d m) (Prediction n)) m :=
  .atIdx (.seq (.seq .fst .snd) .snd) (i.castLE hn)

def packet (d : ℕ) (hn : n ≤ m) : Code (Desk d m) (Raw d n) :=
  .pair (Docket.letters .fst)
    (Read.data (Docket.table .fst) (Docket.rows .fst) (inputAddr d hn))

def solve (q : Atom d n) (hn : n ≤ m) : Inspect (Desk d m) m :=
  .keep (.seq (packet d hn) q)
    (.pair (.seq .snd .fst) (Read.scatter (outputAddr d hn) (.seq .snd .snd)))

theorem packet_ok (hi : Setup g h z a C b) (hr : Lists r σ) (hn : n ≤ m) :
    Cost g (packet d hn) (desk z a C b r) (z,subL σ a,subB σ C,subR σ b)
      (Read.dataW n 42) h := by
  have hp : Docket.Valid g h (.fst : Code (Desk d m) _) (desk z a C b r) z a C b :=
    ⟨Peek.fst ..,hi.low,hi.inj⟩
  have ht := (Peek.snd (A := Docket d m) (B := ListW m) g (Docket.data z a C b)
    r).right.cost (low_track g r.2)
  have hs : Addresses g (inputAddr d hn) (desk z a C b r) σ := fun i => by
    rw [←hr.slots i]
    exact (ht.get (i.castLE hn)).weaken (by decide) le_rfl
  exact (hp.alphabet.pair (hp.data_ok hs)).weaken (by omega) (by omega)

theorem return_ok (g : Gauge K) (D : Docket d m K) (hr : Lists r σ) (hn : n ≤ m)
    (s : Bool) (v : Fin n → K) (hv : Low g h (Prediction n) (s,v)) :
    Cost g (.pair (.seq .snd .fst) (Read.scatter (outputAddr d hn) (.seq .snd .snd)))
      ((D,r),s,v) (s,extend σ v) (Read.scatterW m n 0) (max h (Read.scatterH n h)) := by
  have hl := Peek.fst (A := Desk d m) (B := Prediction n) g (D,r) (s,v)
  have hp := Peek.snd (A := Desk d m) (B := Prediction n) g (D,r) (s,v)
  have hs : Addresses g (outputAddr d hn) ((D,r),s,v) σ := fun i => by
    rw [←hr.slots i]
    exact ((hl.right.right.cost (low_track g r.2)).get (i.castLE hn)).weaken (by decide) le_rfl
  have h₁ := hp.left.cost (h := h) hv.1
  have h₂ := hp.right.cost (h := h) hv.2
  exact (h₁.pair (Read.scatter_ok hs h₂)).weaken (by omega) le_rfl

def Quiet (W : Cells m K) (σ : Fin n → Fin m) :=
  Silent (clean (view W σ)) (Support.all n)

theorem solve_ok (hi : Setup g h z a C b) (hr : Lists r σ) (hn : n ≤ m)
    (hp : Naji.Prime (Edge (view (Rect.normal a C b) σ)))
    (hq : PrincipalCorrect q w P) :
    Checks g (solve q hn) (desk z a C b r) a C b (Quiet (Rect.normal a C b) σ)
      (subW m n w) (subH P m h d) := by
  have hc := packet_ok hi hr hn
  have hs := hq K g h z (subL σ a) (subB σ C) (subR σ b) ⟨hi.inj,hi.low.1.1.1⟩ hi.bound
    hc.low.2.1 hc.low.2.2.1 hc.low.2.2.2
    (Principal.of_prime (sub_local σ hi.pairwise) (sub_active σ hi.active) hp)
  have he := eval_mono P (show h+d+n ≤ h+d+m by omega)
  obtain ⟨⟨s,v⟩,hv,hy⟩ := hs.weaken le_rfl he
  have hu := return_ok g (Docket.data z a C b) hr hn s v hv.low
  have hh : Read.scatterH n (P.eval (h+d+m)) ≤ Read.scatterH m (P.eval (h+d+m)) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _
  refine ⟨_,((hc.seq hv).keep hu).weaken le_rfl (max_le_max le_rfl (max_le_max le_rfl hh)),?_⟩
  rcases hy.witness with ⟨he,hv⟩|⟨he,hv⟩
  · refine .inl ⟨he,?_⟩
    rw [Quiet,view_normal]
    exact Rank2.Prime.silent (sub_local σ hi.pairwise) (sub_active σ hi.active) hv
  · exact .inr ⟨he,(witness_iff (a := a) (B := C) (b := b) σ v).mpr hv⟩

end Rank2.Internal.Sack
