import NR53.AxleNumerator
import NR53.TraceGridBox
import NR53.TraceGridRead
import NR53.SilentCostBoss
import NR53.AxleSample
import NR53.AxleReport
import NR53.StrandQueryCost

/-! Charge constant many scalar entries through the physical plate, never reading a complete row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}
open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}

theorem fixed_measure {a : X → Front.Data F} {j : X → ℕ} {b : X → Front.Card F}
    (p : Fixed F a) (d : Fixed F j) (v : Fixed F b) :
    Fixed F (fun x => measure (a x) (j x) (b x)) :=
  .by_test (d.eq v.fst.fst) (.lit 1) (v.fst.snd.snd.branch
    ((read_cost p v d).div (read_cost p v v.fst.fst)) (.lit 0))

theorem paid_measure (h : ∀ i, (G i).2.2.1 = shine (W i) (Ω i))
    (c : Paid F r (fun i => dropGrid (G i)) T)
    (d : Paid F r K T) (b : Paid F r Q T) (v : Paid F r Ω T) (l : Paid F r W T)
    (e : ∀ i, (W i:ℝ)+1 ≤ T i) :
    Paid F r (fun i => measure (G i) (K i) (Q i)) T := by
  have p := Fixed.var (F:=F) (X:=(Front.Data F × ℕ × Front.Card F) × Grid F)
  have a := p.fst.fst
  have f := a.fst.pair (a.snd.fst.pair (p.snd.pair a.snd.snd.snd))
  have k := fixed_measure f p.fst.snd.fst p.fst.snd.snd
  have t := one_cell k (.fld 0) (fun i => (dropGrid (G i),K i,Q i)) Ω W
  exact (((c.pair (d.pair b)).pair v).pair l).seq ((t.mono e).congr fun i => by
    dsimp only
    rw [← h i]
    rfl)

/-! Charge header access, one reverse order query, reading the secondary coordinate and the scalar ratio. -/
theorem paid_report (b : Paid F r (fun i => dropGrid (G i)) T) (u : Paid F r P T)
    (k : Paid F r K T) (j : Paid F r J T)
    (e : ∀ i, (access (P i).1.1.1:ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F r (fun i => report (asOffice (G i) (P i)) (K i) (J i)) T := by
  have h : Budget T := fun i => (access_budget (fun j => (P j).1.1.1) i).trans (e i)
  have a := Splice.paid_card (B:=G) b u k j e l
  have d := Splice.paid_boss (B:=G) b u k j e l
  have y := Fixed.var (F:=F) (X:=Mem (ℕ × F) × ℕ)
  have f := y.snd.dec (.num 1)
  exact a.pair ((u.fst.snd.snd.pair d).thenFixed (f.pair (y.fst.get f)) h)

theorem paid_norm (h : ∀ i, (G i).2.2.1 = shine (W i) (Ω i))
    (b : Paid F r (fun i => dropGrid (G i)) T) (u : Paid F r P T)
    (k : Paid F r K T) (j : Paid F r J T) (v : Paid F r Ω T) (l : Paid F r W T)
    (e : ∀ i, (access (P i).1.1.1:ℝ) ≤ T i) (t : ∀ i, (K i:ℝ) ≤ T i)
    (m : ∀ i, (W i:ℝ)+1 ≤ T i) :
    Paid F r (fun i => readNorm (asOffice (G i) (P i)) (K i) (J i)) T :=
  paid_measure h b j (paid_report (G:=G) b u k j e t) v l m

/-! The lookup card itself needs only a header, a component query and the votes. -/
theorem fixed_ticket {j k : X → ℕ} {q : X → Header}
    (u : Fixed F j) (v : Fixed F q) (w : Fixed F k) :
    Fixed F (fun x => ticket (F:=F) (j x) (q x) (k x)) :=
  ((v.snd.snd.branch w u).pair
    ((Fixed.by_test (v.snd.fst.eq (.num 0)) (.num 0) (.num 1)).pair v.snd.snd)).pair
      ((Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0)))

theorem fixed_nominee {j k : X → ℕ} {v : X → Tally}
    (z : Fixed F v) (u : Fixed F j) (a : Fixed F k) :
    Fixed F (fun x => nominee (v x) (j x) (k x)) :=
  let p := fixed_choose z a
  Fixed.by_test (p.eq (.num 0)) u (p.dec (.num 1))

theorem paid_elected (b : Paid F r (fun i => dropGrid (G i)) T) (u : Paid F r P T)
    (z : Paid F r Z T) (j : Paid F r J T)
    (e : ∀ i, (access (P i).1.1.1:ℝ) ≤ T i) (l : ∀ i, ((Z i).1.2:ℝ) ≤ T i) :
    Paid F r (fun i => electedAt (Z i) (asOffice (G i) (P i)) (J i)) T := by
  have h : Budget T := fun i => (access_budget (fun j => (P j).1.1.1) i).trans (e i)
  have k := z.fst.snd
  have a := Splice.paid_card (B:=G) b u k j e l
  have t := Union.paid_find z.snd.fst k a.fst h l
  have q := (z.snd.snd.pair (a.fst.pair t)).thenFixed
    (fixed_nominee Fixed.left Fixed.right.fst Fixed.right.snd) h
  have i := (b.snd.fst.pair j).thenFixed (Fixed.left.get Fixed.right) h
  exact (i.pair (a.pair q)).thenFixed (fixed_ticket Fixed.left Fixed.right.fst Fixed.right.snd) h

/-! The field ratio uses two charged implicit office lookups and a bounded number of scalar table accesses. -/
theorem paid_sample (h : ∀ i, (G i).2.2.1 = shine (W i) (Ω i))
    (b : Paid F r (fun i => dropGrid (G i)) T) (u : Paid F r P T)
    (z : Paid F r Z T) (j : Paid F r J T) (v : Paid F r Ω T) (l : Paid F r W T)
    (e : ∀ i, (access (P i).1.1.1:ℝ) ≤ T i) (t : ∀ i, ((Z i).1.2:ℝ) ≤ T i)
    (m : ∀ i, (W i:ℝ)+1 ≤ T i) :
    Paid F r (fun i => sample (Z i) (asOffice (G i) (P i)) (J i)) T := by
  have q : Budget T := fun i => (access_budget (fun j => (P j).1.1.1) i).trans (e i)
  have a := paid_elected (G:=G) b u z j e t
  have f := paid_norm h b u z.fst.snd j v l e t m
  have g := paid_norm h b u z.fst.snd a.fst.fst v l e t m
  exact a.pair ((a.pair (f.pair g)).thenFixed
    (Fixed.left.fst.snd.snd.branch (Fixed.right.fst.div Fixed.right.snd) (.lit 0)) q)

/-! A reusable physical representation of the complete next map, with one paid call per index. -/
abbrev Surface (F : Type) := Display F × (Front.Data F × Tablet F) × Scope.Plate F × ℕ

def picture (z : Surface F) := putGrid z.2.1.1 (shine z.2.2.2 z.2.2.1)
def inspect (z : Surface F) (i : ℕ) := sample z.1 (asOffice (picture z) z.2.1.2) i

def queryRate (z : Surface F) := access z.2.1.2.1.1.1 + z.1.1.2 + (z.2.2.2+1)

theorem paid_inspect {A₀ : I → Surface F} (b : Paid F r A₀ T) (j : Paid F r J T)
    (v : ∀ i, (queryRate (A₀ i):ℝ) ≤ T i) :
    Paid F r (fun i => inspect (A₀ i) (J i)) T := by
  let B := fun i => picture (A₀ i)
  have q : Paid F r (fun i => dropGrid (B i)) T := by
    have h : Budget T := fun i =>
      le_trans (show (1:ℝ) ≤ queryRate (A₀ i) by
        simp only [queryRate,Nat.cast_add,Nat.cast_one];linarith [Nat.cast_nonneg
          (α:=ℝ) (A₀ i).1.1.2,Nat.cast_nonneg (α:=ℝ) (A₀ i).2.2.2,
          Nat.cast_nonneg (α:=ℝ) (access (A₀ i).2.1.2.1.1.1)]) (v i)
    have a := Fixed.var (F:=F) (X:=Front.Data F)
    exact b.snd.fst.fst.thenFixed (a.fst.pair
      (a.snd.fst.pair ((Fixed.lit 0).empty.empty.pair a.snd.snd.snd))) h
  refine paid_sample (G:=B) (fun _ => rfl) q b.snd.fst.snd b.fst j
    b.snd.snd.fst b.snd.snd.snd ?_ ?_ ?_
  · exact fun i => le_trans (Nat.cast_le.mpr (by unfold queryRate;omega)) (v i)
  · exact fun i => le_trans (Nat.cast_le.mpr (by unfold queryRate;omega)) (v i)
  · intro i
    rw [← Nat.cast_one,← Nat.cast_add]
    exact le_trans (Nat.cast_le.mpr (by unfold queryRate;omega)) (v i)

theorem inspect_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Surface F × ℕ) (Sample F)) (C : ℕ), ∀ z i,
      (p.run (z,i)).1 = inspect z i ∧ (p.run (z,i)).2 ≤ C*queryRate z := by
  let a := Paid.input (F:=F) (a:=id (α:=Surface F × ℕ)) (T:=fun z => (queryRate z.1:ℝ))
  obtain ⟨p,C,t⟩ := paid_inspect a.fst a.snd (fun _ => le_rfl)
  exact ⟨p,C,fun z i => ⟨(t (z,i)).1,by exact_mod_cast
    (show ((p.run (z,i)).2:ℝ) ≤ C*(queryRate z:ℝ) from (t (z,i)).2)⟩⟩

end NR53.Reserve.Strand
