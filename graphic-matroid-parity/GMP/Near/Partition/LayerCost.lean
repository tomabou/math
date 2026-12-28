import GMP.Near.Partition.Layers

/-!
# Charging the two layer constructions
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Reduction.ArrayCode

def cost (c : Config) (R M U : ℕ) :=
  R+c.N+c.K+c.H+M+1+(c.D+1)*U

def primaryCost {k : ℕ} (z : First k) :=
  cost z.1.config z.1.R z.1.M z.x.a.size

def secondaryCost {k : ℕ} (z : Both k) :=
  cost z.1.1.config z.1.columns (secondSize k z.1) z.y.a.size

def layersCost {k : ℕ} (z : Both k) :=
  z.1.1.1.1.1+1+primaryCost z.1+secondaryCost z+2

variable {k R i j A B C t u v : ℕ} {c : Config} {y : Layer k}
  {s : Near.Source k} {z : First k} {f : Bool}

theorem Prepared.budget (h : Prepared c R f y) (eq : y.1.size = i) :
    Archive.budget (c,R,y.1) = cost c R i (y.frame c).a.size := by
  simp only [Archive.budget,cost,h.size,eq]

private theorem sum {m b : ℕ} (pos : m+1 ≤ b) (a : t ≤ A*(m+1)) (d : u ≤ B*b)
    (l : v ≤ C) : t+(v+u+1)+1 ≤ (A+B+C+2)*b := by
  have hi := a.trans (Nat.mul_le_mul_left A pos)
  have endCost : C ≤ C*b := by simpa using Nat.mul_le_mul_left C (show 1 ≤ b by omega)
  simp only [Nat.add_mul]
  omega

theorem firstStage_spec {p : Base k → Run (Sheet k)} {q : Archive.Input k → Run Output}
    (h : Near.Ready s)
    (a : Exact s.2.2.size (firstClip s) (p (s,header s)).1 ∧
      (p (s,header s)).2 ≤ A*(s.2.2.size+1))
    (b : ∀ x : Archive.Input k, ValidInput x →
      Prepared x.1 x.2.1 f (x.2.2,(q x).1) ∧ (q x).2 ≤ B*Archive.budget x) :
    let v := firstStage p q (s,header s)
    let z := ((s,header s),v.1)
    Primary f z ∧ v.2 ≤ (A+B+0+2)*primaryCost z := by
  have valid := validFirst h a.1
  obtain ⟨built,work⟩ := b _ valid
  have eq := built.budget a.1.size
  rw [eq] at work
  have bound := sum (m := s.2.2.size) (by unfold cost; omega) a.2 work (le_rfl (a := 0))
  simp only [firstStage,stage,Cost.bind,keep]
  exact ⟨⟨h,rfl,built,a.1⟩,(show (p (s,header s)).2+(q _).2+1 ≤ _ from
    Nat.add_le_add_right (Nat.add_le_add_left (by omega) _) _).trans bound⟩

theorem first_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ s : Near.Source k, Near.Ready s →
      let v := first F f k (s,header s)
      let z := ((s,header s),v.1)
      Primary f z ∧ v.2 ≤ C*primaryCost z := by
  obtain ⟨A,a⟩ := table_spec (firstSize (F := F) k) (firstFormula k) (dummy k)
  obtain ⟨B,b⟩ := prepare_spec F f k
  refine ⟨A+B+0+2,?_⟩
  intro s h
  exact firstStage_spec (p := firstSheet F k) (q := prepare F f k) h (a (s,header s)) b

theorem secondStage_spec {p : First k → Run (Sheet k)}
    {q : Archive.Input k → Run Output} {a : First k × Sheet k → Run ℕ}
    (h : Primary f z)
    (v : Exact (secondSize k z) (secondClip f z) (p z).1 ∧
      (p z).2 ≤ A*(secondSize k z+1))
    (m : (a (z,(p z).1)).1 = z.columns) (u : (a (z,(p z).1)).2 ≤ C)
    (b : ∀ x : Archive.Input k, ValidInput x →
      Prepared x.1 x.2.1 f (x.2.2,(q x).1) ∧ (q x).2 ≤ B*Archive.budget x) :
    let t := secondStage p a q z
    StoredBoth f (z,t.1) ∧ t.2 ≤ (A+B+C+2)*secondaryCost (z,t.1) := by
  obtain ⟨built,work⟩ := b _ (h.validSecond v.1)
  have eq := built.budget v.1.size
  rw [eq] at work
  have bound := sum (m := secondSize k z) (by unfold cost; omega) v.2 work u
  simp only [secondStage,stage,Fixed.pass,Cost.bind,keep,m]
  exact ⟨⟨h,built,v.1⟩,bound⟩

theorem second_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ z : First k, Primary f z →
      let v := second F f k z
      StoredBoth f (z,v.1) ∧ v.2 ≤ C*secondaryCost (z,v.1) := by
  obtain ⟨A,a⟩ := table_spec (sizeFormula (F := F) k) (secondFormula f k) (dummy k)
  obtain ⟨B,b⟩ := prepare_spec F f k
  obtain ⟨C,c⟩ := (columnFormula (F := F) k).bounded
  refine ⟨A+B+C+2,?_⟩
  intro z h
  exact secondStage_spec (p := secondSheet F f k) (q := prepare F f k)
    (a := (columnFormula (F := F) k).run) h (a z) ((columnFormula k).value _) (c _) b

end GMP.Near.Partition
