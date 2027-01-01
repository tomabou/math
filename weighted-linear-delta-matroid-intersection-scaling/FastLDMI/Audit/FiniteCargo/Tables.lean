import FastLDMI.Audit.FiniteCargo.Script
import FastLDMI.Audit.FiniteCargo.Visit
import FastLDMI.Global.Cache.Start
import FastLDMI.Global.Cache.Update

/-! Common support of the book and of the register in a memory. Both tables can be represented by rows indexed by the same Fin L. -/

namespace FastLDMI.FiniteCargo
open LDMI Global Global.Slate Pulse
noncomputable section

variable {V W K : Type} {L : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K]

def Within (L : ℕ) (x : Cache.Memory V W K) : Prop :=
  ∀ i k, L ≤ k → x.2.1 i k = none ∧ x.2.2.1 i k = none

def Stored (x : Cache.Memory V W K) : Prop := ∃ L, Within L x

variable {x : Cache.Memory V W K}

theorem Within.iff_rows :
    Within L x ↔ Rows L x.2.1 ∧ Rows L x.2.2.1 :=
  ⟨fun h => ⟨fun i k t => (h i k t).1,fun i k t => (h i k t).2⟩,
    fun ⟨a,b⟩ i k t => ⟨a i k t,b i k t⟩⟩

theorem Within.mono (h : Within L x) {M : ℕ} (u : L ≤ M) : Within M x :=
  fun i k e => h i k (u.trans e)

theorem Within.finite (h : Within L x) :
    total (limitRow x.2.1 L) = x.2.1 ∧ total (limitRow x.2.2.1 L) = x.2.2.1 :=
  let f := Within.iff_rows.mp h
  ⟨f.1.finite,f.2.finite⟩

theorem Stored.finite (h : Stored x) :
    ∃ (L : ℕ) (b : V → Fin L → Option (Manual.Node V K))
      (r : V → Fin L → Option (Slate.Item V W K)),
        total b = x.2.1 ∧ total r = x.2.2.1 := by
  obtain ⟨L,g⟩ := h
  exact ⟨L,_,_,g.finite⟩

variable [Fintype V] [Fintype W] [DecidableEq K]
  (q : Passage.Device V W) (σ : Solver K) (X : Arbor.Store V K)
  (u : 2 < L) (w : q.c.v.len < L)
include u w

theorem organized :
    Fits L (Cache.organize q X).val.1 ∧ Rows L (Cache.organize q X).val.2 := by
  let C := (Pulse.mask q.c.v (fun _ => ref true)).val
  have h := execute_fits q.c.v q.ω q.c.d u w C X
  exact ⟨h,h.catalog q.c.v⟩

theorem start (mate : V → V) (B : Matrix V V K) :
    Within L (Cache.start q σ X mate B).val := by
  obtain ⟨a,b⟩ := organized q X u w
  have h : Rows L (Cache.fresh q B).val.1 := rows_empty q.c.v
  exact Within.iff_rows.mpr ⟨b,h.run true q σ mate (Slate.empty q.c.v false).val
    (x:=(Cache.fresh q B).val) (B:=(Cache.organize q X).val.1) (fun _ => a)⟩

theorem Within.revise (h : Within L x) (old new : V → V) (D : Finset V)
    (f : Cache.Shift V W K) (p : ∀ y, (f y).val.1 = y.1) :
    Within L (Cache.revise q σ X old new D f x).val := by
  let S := (Cache.organize q X).val.1
  let k := (Seek.run q.c.v D x.2.1 S).val
  let y := (Lineup.run false q σ old k x.1 x.2.2).val
  obtain ⟨a,b⟩ := organized q X u w
  have z := (Within.iff_rows.mp h).2
  have j : Rows L y.1 :=
    z.run false q σ old k (x:=x.2.2) (B:=x.1) (fun e => nomatch e)
  have t : Rows L (f y).val.1 := by rw [p]; exact j
  exact Within.iff_rows.mpr ⟨b,t.run true q σ new k (x:=(f y).val) (B:=S) (fun _ => a)⟩

end
end FastLDMI.FiniteCargo
