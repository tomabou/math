import Rank2.Prime.TreeOrder
import Rank2.Prime.Unit

/-! A potential along the spanning tree. Every prefix is connected. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}
variable {μ : Fin m → ℕ}
namespace Voltage
open Two
variable {f r : Fin m → K} {c : K}


def radii (W : Cells m K) (p : Fin m → Fin m) (i : Fin m) := gap W i (p i)

def Agrees (W : Cells m K) (p τ : Fin m → Fin m) (o : Fin m) (μ : Fin m → ℕ)
    (n : ℕ) (f : Fin m → K) :=
  ∀ i, μ i < n → i ≠ o → f i = weight W (radii W p) i (τ i) + f (τ i)

def next (W : Cells m K) (p τ : Fin m → Fin m) (f : Fin m → K) (i : Fin m) :=
  Function.update f i (weight W (radii W p) i (τ i) + f (τ i))

omit [DecidableEq K] in
theorem advance (ho : Order W o σ τ μ) (hf : Agrees W p τ o μ n f) (i : Fin m) (hi : i.val = n) :
    Agrees W p τ o μ (n+1) (next W p τ f (σ i)) := by
  intro j hj h
  have he := (ho.step j h).1
  have ht : μ (σ i) = n := (ho.slot i).trans hi
  have hu : τ j ≠ σ i := fun e => by rw [e,ht] at he; omega
  rw [next,Function.update_of_ne hu]
  by_cases hji : j = σ i
  · rw [hji,Function.update_self]
  rw [Function.update_of_ne hji]
  apply hf _ _ h
  obtain ⟨k,rfl⟩ := ho.onto j
  rw [ho.slot] at hj ⊢
  exact lt_of_le_of_ne (by omega) (fun he' => hji (congrArg σ (Fin.ext (he'.trans hi.symm))))

def before (μ : Fin m → ℕ) (i : Fin m) (j : Fin m) := μ j < i.val

omit [DecidableEq K] in
theorem connected (ho : Order W o σ τ μ) (hg : Naji.Prime (Edge W))
    (hj : before μ i j) (hk : before μ i k) : Linked (Edge W) (before μ i) j k := by
  have hc : ∀ u, before μ i u → Linked (Edge W) (before μ i) u o := by
    refine ho.toPlanted.rise (P := fun u => before μ i u → Linked (Edge W) (before μ i) u o) ?_ ?_
    · exact linked_self _
    intro u hu ih hv
    have hh := ho.step u hu
    exact (ih (hh.1.trans hv)).prepend hh.2 hv
  have hd : ∀ u, before μ i u → Linked (Edge W) (before μ i) j u := by
    refine ho.toPlanted.rise (P := fun u => before μ i u → Linked (Edge W) (before μ i) j u) ?_ ?_
    · exact fun _ => hc _ hj
    intro u hu ih hv
    have hh := ho.step u hu
    exact (ih (hh.1.trans hv)).step (hg.symm hh.2) hv
  exact hd k hk

def clash (W : Cells m K) (p σ : Fin m → Fin m) (f : Fin m → K) (i j : Fin m) :=
  j.val < i.val ∧ Edge W (σ i) (σ j) ∧
    f (σ i) - f (σ j) ≠ weight W (radii W p) (σ i) (σ j)
def stable (W : Cells m K) (p σ : Fin m → Fin m) (f : Fin m → K) (n : ℕ) :=
  ∀ i : Fin m, i.val < n → ∀ j, ¬clash W p σ f i j

omit [DecidableEq K] in
theorem local_exact (ht : (2 : K) = 0) (ho : Order W o σ τ μ) (hg : Naji.Prime (Edge W))
    (hf : stable W p σ f n) :
    ExactOn W (radii W p) f (fun j => μ j < n) := by
  intro i j hi hj e
  obtain ⟨i,rfl⟩ := ho.onto i
  obtain ⟨j,rfl⟩ := ho.onto j
  rw [ho.slot] at hi hj
  rcases lt_trichotomy i.val j.val with h|h|h
  · have he : f (σ j) - f (σ i) = weight W (radii W p) (σ j) (σ i) :=
      not_not.mp (fun hn => hf _ hj i ⟨h,hg.symm e,hn⟩)
    rw [Two.reverse ht,←he,neg_sub]
  · exact (hg.ne e (congrArg σ (Fin.ext h))).elim
  exact not_not.mp (fun hn => hf _ hi j ⟨h,e,hn⟩)

omit [DecidableEq K] in
theorem obstructed (ht : (2 : K) = 0) (ho : Order W o σ τ μ) (hg : Naji.Prime (Edge W))
    (hm : Magnitude W (radii W p) c) (hw : Standard W) (hs : Straight W)
    (ha : Agrees W p τ o μ m f) (hf : stable W p σ f i.val)
    (h : ∃ j, clash W p σ f i j)
    (hx : WedgesOn W (fun a => a = σ i ∨ before μ i a)) :
    ∃ a b, Edge W (σ i) a ∧ Edge W (σ i) b ∧ Edge W a b ∧
      ¬Two.Triangle W (radii W p) (σ i) a b := by
  obtain ⟨j,hj,e,hn⟩ := h
  have hl : before μ i (σ j) := by rw [before,ho.slot]; exact hj
  have hn' : σ i ≠ o := by
    intro he
    have hr : ∀ u, μ o ≤ μ u := ho.toPlanted.rise le_rfl fun u hh ih => ih.trans (ho.step u hh).1.le
    exact hj.not_ge (by rw [←ho.slot i,he,←ho.slot j]; exact hr _)
  have hs' := ho.step (σ i) hn'
  have hu : before μ i (τ (σ i)) := by rw [before,←ho.slot i]; exact hs'.1
  refine obstruct ht hm hw hs hx (by rw [before,ho.slot];simp)
    (connected ho hg hu hl) (local_exact ht ho hg hf) hs'.2 e ?_
  rw [←ha _ (ho.lt _) hn']
  exact fun h => hn (sub_eq_iff_eq_add.mpr h)

end Voltage

end Scan

end Rank2.Prime
