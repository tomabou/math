import GMP.Near.Archive.Cost
import GMP.Near.Cascade.Query

/-!
# One coordinate of the two-level partition

A layer records a sheet of scalar rows, the sampled archive, and
the order of all entry and exit events without probes. The physical
store remains at the caller throughout construction.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Reduction.ArrayCode

abbrev Layer (k : ℕ) := Sheet k × Data × Cascade.Atlas
abbrev Output := Data × Cascade.Atlas

abbrev Pending (k : ℕ) := Archive.Input k × Data

def catalog (k : ℕ) (v : Pending k) :=
  Cascade.build (Cascade.task (chart v.1.1 v.2) v.1.2.1 v.1.1.K)

def prepare (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :=
  stage (Archive.build F f k) (catalog k)

def Layer.frame {k : ℕ} (y : Layer k) (c : Config) := chart c y.2.1
def Layer.owner {k : ℕ} (y : Layer k) (i : ℕ) := (Archive.get k (y.1,i)).1
def Layer.payload {k : ℕ} (y : Layer k) (i : ℕ) := (Archive.get k (y.1,i)).2

def Layer.entry {k : ℕ} (y : Layer k) (i : ℕ) : Codec.Entry k :=
  (Archive.book k y.2.1 i (y.owner i),y.payload i)

structure Prepared {k : ℕ} (c : Config) (R : ℕ) (f : Bool) (y : Layer k) : Prop where
  stored : Stored (c,R,y.1) f y.2.1
  atlas : Cascade.Ordered (y.frame c) R c.K y.2.2

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

abbrev Extra (k : ℕ) :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × Sheet k × (Sample.Tape × Sample.Tape) ×
    (Array ℕ × Virtual.Journal × Sample.Tape) × Array ℕ × Array ℕ

theorem checkedCatalogAux (k : ℕ) (p : Cascade.Source → Run Cascade.Atlas)
    (ok : Checked F (fun z => keep z (p z))) :
    Checked F (fun z : Pending k => keep z
      (p (Cascade.task (chart z.1.1 z.2) z.1.2.1 z.1.1.K))) := by
  have a : Move F (fun z : Pending k =>
      ((z.1.1.1,z.1.2.2,z.2.1,z.2.2.1.2,z.2.2.2),
       (z.1.2.1,z.1.1.1.2.1,z.1.1.1.2.2.1),z.1.1.2,z.2.2.1.1)) := by
    certify_cost
  have b : Move F (fun z : Extra k × Cascade.Source =>
      (((z.1.1,z.2.2.1),z.2.1.1,z.1.2.1),z.1.2.2.1,
        (z.2.2.2,z.1.2.2.2.1),z.1.2.2.2.2)) := by
    certify_cost
  simp only [Cascade.task,chart,Config.K,Config.H,Config.N,Config.D,Config.s,
    Frame.H,Frame.s,Frame.a]
  exact checkedFocus (p := p) a b (fun _ => rfl) ok

theorem checkedCatalog (k : ℕ) : Checked F (fun z => keep z (catalog k z)) :=
  checkedCatalogAux k Cascade.build Cascade.checkedBuild

theorem checkedPrepare (f : Bool) (k : ℕ) :
    Checked F (fun s => keep s (prepare F f k s)) :=
  checkedStage (Archive.checkedBuild f k) (checkedCatalog k)

end Syntax

variable {k R i : ℕ} {y : Layer k} {c : Config} {f : Bool}

theorem Prepared.loaded (h : Prepared c R f y) (hi : i < y.1.size) :
    Loaded (y.frame c) R f (y.entry i) := h.stored.loaded hi

theorem Prepared.sound (h : Prepared c R f y) : Typed.Sound (y.frame c) R c.K :=
  h.stored.sound

theorem Prepared.size (h : Prepared c R f y) :
    (y.frame c).a.size = archiveSize R y.1.size k c.G := h.stored.size

theorem Prepared.occupied (h : Prepared c R f y) : R < (y.frame c).a.size :=
  h.stored.occupied

theorem Prepared.setup (h : Prepared c R f y) : Setup c := h.stored.input.setup

theorem Prepared.fit (h : Prepared c R f y) : (y.frame c).H ≤ (y.frame c).D^36 :=
  h.stored.fit

theorem catalog_spec {s : Archive.Input k} {d : Data} (h : Stored s f d) :
    let z := catalog k (s,d)
    Cascade.Ordered (chart s.1 d) s.2.1 s.1.K z.1 ∧ z.2 ≤ 700*budget s := by
  obtain ⟨ordered,cost⟩ := Cascade.build_spec (x := chart s.1 d) h.sound.tree.toLinked
  refine ⟨ordered,cost.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [h.size]
  have height : (chart s.1 d).H = s.1.H := rfl
  rw [height,budget,Nat.succ_mul]
  omega

theorem prepare_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ s : Archive.Input k, ValidInput s →
      let z := prepare F f k s
      Prepared s.1 s.2.1 f (s.2.2,z.1) ∧ z.2 ≤ C*budget s := by
  obtain ⟨A,all⟩ := Archive.build_spec F f k
  refine ⟨A+701,?_⟩
  intro s h
  obtain ⟨stored,cost⟩ := all s h
  obtain ⟨ordered,work⟩ := catalog_spec stored
  simp only [prepare,stage,Cost.bind,keep]
  refine ⟨⟨stored,ordered⟩,?_⟩
  have : 1 ≤ budget s := by unfold budget; omega
  rw [Nat.add_mul]
  omega

end GMP.Near.Partition
