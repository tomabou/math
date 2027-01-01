import FastLDMI.Audit.Signed.Motion
import FastLDMI.Unroll.Tape
import FastLDMI.Canopy.Gauge

/-!
# Source of the price columns used by the one-source solver

Follow only the active root and child at a given coordinate. A tape
read changes no label and only selects a copied price from this path.
The lists below are used solely in the proof. Dormant rows in old
snapshots outside the coordinate's component do not enter the bound.
-/
open LDMI Matrix Finset
namespace FastLDMI.Audit.Signed
open Arbor Unroll

variable {V K : Type}

def below (i : V) : Twig V K → List ℤ
  | .point | .pair .. => []
  | .fork _ _ b a => b.q i :: below i (a (b.m i))

def onFile (s : Stripe V K) (i : V) : List ℤ :=
  s.q i :: below i (s.nodes (s.m i))

def Filed (x : Arbor.Store V K) (b : ℤ) :=
  ∀ i, ∀ u ∈ onFile (stripe x) i, |u| ≤ b

theorem Filed.current {x : Arbor.Store V K} {b : ℤ} (u : Filed x b) :
    Box x.q b := fun i => u i (x.q i) (List.mem_cons_self ..)

variable [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {D : Finset V} {s t : Stripe V K}
    {A L : Matrix V V K} {e : Unroll.Event V K} {r : List (Unroll.Event V K)}

theorem pop_sources (a : Unroll.Step P D s L e t A) (i : V) :
    onFile s i ⊆ onFile t i := by
  cases a with
  | @branch x X h l f b M c o =>
    by_cases p : t.m i = h
    · simp only [onFile,opening,if_pos (o.sub p),p,if_true,o.tag,below]
      exact List.subset_cons_of_subset _ (List.Subset.refl _)
    simp only [onFile,opening,if_neg p,o.valid.fixed]
    exact List.Subset.refl _

theorem tape_sources (a : Extracted P D s L r t A) (i : V) :
    onFile s i ⊆ onFile t i := by
  induction a with
  | nil => exact List.Subset.refl _
  | snoc _ b ih => exact List.Subset.trans ih (pop_sources b i)

variable [DecidableEq K] {x : Arbor.Store V K}

theorem tape_read (v : Axis V) (a : Alt P.mat) (f : Arbor.Forest P All x L) (i : V) :
    (unroll v x).val.1.q i ∈ onFile (stripe x) i := by
  obtain ⟨⟨_,k⟩,_,_⟩ := Unroll.verified v (Harvest.Code.nilPivot (P:=P) a x.q) f
  exact tape_sources k i (List.mem_cons_self ..)

theorem Filed.archive {b : ℤ} (h : Filed x b) (v : Axis V) (a : Alt P.mat)
    (f : Arbor.Forest P All x L) :
    Box (unroll v x).val.1.q b := fun i => h i _ (tape_read v a f i)

end FastLDMI.Audit.Signed
