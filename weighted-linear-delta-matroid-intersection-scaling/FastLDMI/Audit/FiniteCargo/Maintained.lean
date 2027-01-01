import FastLDMI.Audit.FiniteCargo.Memory
import FastLDMI.CellAudit.Trials

/-! The selected controller always installs bounded tables. Its response and refresh preserve any common bound meeting the two width tests. -/

namespace FastLDMI.FiniteCargo
open LDMI LDMI.Check Global Global.Cache Pulse
noncomputable section

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [Field K] [DecidableEq K] {n L : ℕ} {r : Rig T I K n} {G : Cargo T I K}
variable {c : Marked.Controller T I K} {p : Finder.Plate.Process T I K}

variable (h : CellAudit.Linked r p c) (u : 2 < L) (w : r.axes.len < L)
  (a : I → ℤ) (x : Packet T I K)
include h u w

theorem Fixed.boot (z : Cache.Raw T I K) : Fixed r L (Marked.boot c z).val.2 := by
  simp only [Marked.boot,Marked.initial,bind_val,test_val,Pulse.join,h.install]
  split
  · exact fixed_install u w _ _
  exact Fixed.absent r

theorem Fixed.watch : Fixed r L (Marked.watchProgram c a x).val.2.2 := by
  simp only [Marked.watchProgram,Marked.installAt,Marked.attach,bind_val,
    Pulse.join,Pulse.snd,h.install]
  exact fixed_install u w _ _

theorem Fixed.response (s : Fixed r L x.2.2) (o : Marked.Answer T I) :
    Fixed r L (Marked.respond c a x o).val.1.2.2 := by
  cases o with
  | none => exact s
  | some y =>
    simp only [Marked.respond,Pulse.cases,Marked.exchange,Marked.attach,bind_val,
      Pulse.join,Pulse.snd,h.next]
    exact s.next u w _ _ _

theorem Fixed.refresh (s : Fixed r L G) (l : Finset T) (X : Arbor.Store (Axes T I) K) :
    Fixed r L (c.side.update l X G).val := by
  rw [h.update]
  exact s.update u w _ _

omit u w

theorem boot (z : Cache.Raw T I K) : Bounded r (Marked.boot c z).val.2 :=
  (Fixed.boot h (L:=max 2 r.axes.len+1) (by omega) (by omega) z).bounded

theorem watch : Bounded r (Marked.watchProgram c a x).val.2.2 :=
  (Fixed.watch h (L:=max 2 r.axes.len+1) (by omega) (by omega) a x).bounded

theorem response (s : Bounded r x.2.2) (o : Marked.Answer T I) :
    Bounded r (Marked.respond c a x o).val.1.2.2 := by
  obtain ⟨_,j,k,f⟩ := s.enlarge
  exact (Fixed.response h j k a x f o).bounded

theorem refresh (s : Bounded r G) (l : Finset T) (X : Arbor.Store (Axes T I) K) :
    Bounded r (c.side.update l X G).val := by
  rw [h.update]
  exact s.update _ _

theorem Fixed.attempt (j : 2 < L) (k : r.axes.len < L)
    {x : Packet T I K} {a : I → ℤ} {b : ℕ × ℕ} {y : Packet T I K × ℕ} {t : ℕ}
    (s : Fixed r L x.2.2) (v : Marked.attempt c a (x,b) y t) :
    Fixed r L y.1.2.2 := by
  obtain ⟨o,_,_,e,_⟩ := v
  subst y
  exact Fixed.response h j k a x s o

theorem attempt {x : Packet T I K} {a : I → ℤ}
    {b : ℕ × ℕ} {y : Packet T I K × ℕ} {t : ℕ}
    (s : Bounded r x.2.2) (v : Marked.attempt c a (x,b) y t) :
    Bounded r y.1.2.2 := by
  obtain ⟨_,j,k,f⟩ := s.enlarge
  exact (Fixed.attempt h j k f v).bounded

end
end FastLDMI.FiniteCargo
