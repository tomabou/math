import Rank2.Fast.PrefixCode

/-! Decoding the final labels. An empty query has no comparisons or
addresses to construct. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
namespace Label
variable {x : Fin n → K} {a : Fin n → ℕ} {s : Support n}
open Code

def label (p : Probe d n) (ht : 0 < n) (t : ℕ) : Labels d n :=
  (.pair .arg (.tab fun _ => .number 0) : Code (SeriesIn d n) (Working d n)).seq
    ((repeatBits p t).seq (.tab fun i => .bounded (atIdx .snd i) ⟨0,ht⟩))

theorem label_ok {p : Probe d n} (hp : Checks p w P) (hn : 0 < n) (ht : n ≤ 2^t) :
    LabelsOK (label p hn t) (9*n+t*(n*33+w)) P := by
  intro K _ _ g b h z x hz hx
  obtain ⟨a,ha,he⟩ := repeat_ok hp hz hx (initial x ht)
  let r : Fin n := ⟨0,hn⟩
  let f := fun i => if h : a i < n then (⟨a i,h⟩ : Fin n) else r
  have h₀ : Meets ((Code.arg : Code (SeriesIn d n) _).run (height g) (z,x)) (z,x) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ (_ : Fin n) : Meets ((Code.number 0 : Code (SeriesIn d n) _).run
      (height g) (z,x)) 0 1 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ (i : Fin n) : Meets ((.bounded (atIdx .snd i) r : Code (Working d n) _).run
      (height g) ((z,x),a)) (f i) 4 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hr := seq_meets (pair_meets h₀ (Code.tab_meets h₁)) (seq_meets ha (Code.tab_meets h₂))
  rw [Fintype.card_fin] at hr
  exact ⟨f,hr.weaken (by omega) (by omega),found he r⟩

theorem no_query (d : ℕ) (P : ℕ[X]) :
    LabelsOK (.tab fun i => .addr i : Labels d 0) 0 P := by
  intro K _ _ g b h z x _ _
  refine ⟨fun i => i,?_,fun i => rfl,fun i => Fin.elim0 i⟩
  simp [Code.run,Run.tab,Run.Meets,Run.step]

structure Counts where
  n : ℕ
  m : ℕ
  b : ℕ
  h : ℕ
  hm : m ≤ 2*n

theorem probe_bits (P Q : ℕ[X]) :
    ∃ R : ℕ[X], ∀ n m, m ≤ 2*n → ∀ b h, probeBits P Q b m h ≤ R.eval (b+n+h) := by
  let L := fun x : Counts => x.b+x.n+x.h
  have hn : Poly L Counts.n := Poly.basic fun x => by unfold L; omega
  have hb : Poly L Counts.b := Poly.basic fun x => by unfold L; omega
  have hh : Poly L Counts.h := Poly.basic fun x => by unfold L; omega
  have h₂ := Poly.const L 2
  have h₅ := hh.add (Poly.const L 5)
  have hm : Poly L Counts.m := (h₂.mul hn).mono Counts.hm
  have ht := tree_poly 2 hm h₅
  have ha := hb.add (h₂.mul hm)
  obtain ⟨R,hR⟩ := (h₅.add (Poly.eval P (ha.add (ht.add h₂)))).add
    (Poly.eval Q (ha.add ((hh.add ht).add h₂)))
  exact ⟨R,fun n m hm b h => hR ⟨n,m,b,h,hm⟩⟩

end Label
end Rank2.Fast

