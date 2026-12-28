import GMP.Near.Cascade.Prefix
import GMP.Near.Fixed.Compile

/-!
# Recovering the anchor without a stack query
-/

namespace GMP.Near.Cascade

open GMP.Cluster GMP.Near.Radix GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route
open GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Request := Frame × Atlas × ℕ × ℕ

def queryKey (z : Request) := key z.1 z.2.1 z.2.2.1 z.2.2.2
def queryReport (z : Request) := report z.1 z.2.1 z.2.2.1 z.2.2.2

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def keyFormula : Formula F queryKey := by fixed_formula
def reportFormula : Formula F queryReport := by fixed_formula

end Syntax

variable {x : Frame} {R K r u v i j e q p : ℕ} {d : Atlas}

theorem Ordered.peak (h : Ordered x R K d) (live : Live x.a (e/2)) :
    Peak x.s x.a (Open x.a d.1 (position d.1 e+1)) (top x e) := by
  generalize eq : e/2 = u at live
  have cases : e = enter u ∨ e = leave u := by unfold enter leave; omega
  rcases cases with rfl|rfl
  · rw [top,ite_eq_left (show enter u%2 = 0 by unfold enter; omega),location_enter]
    exact (Peak.here live x.s).congr (fun _ => (h.sweep.entered live _).symm)
  rw [top,ite_eq_right (show leave u%2 ≠ 0 by unfold leave; omega),location_leave]
  exact (h.link.link live).predecessor.congr (fun _ => (h.sweep.left live _).symm)

theorem Ordered.report (h : Ordered x R K d) (hr : r < R)
    (t : Query x d r q p) (hq : Valid K q) :
    Anchor x.s x.a r q (Cascade.report x d r p) := by
  have root := h.root_open hr t hq
  have pos := root.2.1
  rw [← h.left hr] at pos
  have nz : p ≠ 0 := by omega
  have lt : p-1 < length d r := by have := t.length; omega
  have live := (h.active hr lt).1
  have peak := h.peak live
  rw [h.at_event hr lt,show start d r+(p-1)+1 = start d r+p by omega] at peak
  rw [Cascade.report,ite_eq_right nz]
  exact ⟨(h.open_exact hr t hq _).mp (peak.active root),
    fun u enc => peak.above ((h.open_exact hr t hq u).mpr enc)⟩

end GMP.Near.Cascade
