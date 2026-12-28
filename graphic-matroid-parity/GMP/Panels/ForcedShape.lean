import GMP.Panels.BagScene

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

theorem entrance_grade (f : h.unpack r = some (.inr d)) (e : Scene.descends h r) :
    h.rank r = h.birth d.group + d.step := by
  rw [h.degree f,indexLevel,min_eq_left ((h.lower d.live).mpr ((Scene.descends_iff f).mp e).1)]
  rfl

theorem exit_grade (f : h.unpack r = some (.inr d)) (e : ¬ Scene.descends h r) :
    h.rank r + (h.birth d.group + d.step) = 2*k+2 := by
  rw [h.degree f]
  have hi : k+1 ≤ h.altitude d.group d.step := by
    by_cases b : second r = true
    · exact (h.central_band.mp ((h.ready f).2 b)).symm.le
    have gt : ¬h.lowExit d.group d.step :=
      fun lo => e ((Scene.descends_iff f).mpr ⟨lo,Bool.eq_false_iff.mpr b⟩)
    exact (Nat.lt_of_not_ge gt).le
  have cap := h.extent d.live
  unfold indexLevel inAltitude
  unfold altitude at *
  omega

theorem mouth_of {J : h.Peak} (f : h.unpack r = some (.inr d)) (e : d.group = .inl J) :
    h.shellAt J d.step r := by
  obtain ⟨g,j,q,l,v⟩ := d
  change g = .inl J at e
  subst g
  exact ⟨q,v,h.at_loc f,h.ready f⟩

variable {h}

theorem Low.facts (e : h.Low J i r) :
    ∃ d, h.unpack r = some (.inr d) ∧ d.group = .inl J ∧
      h.base J.val + d.step = i+1 ∧ second r = false := by
  obtain ⟨⟨d,read,g⟩,lev,left⟩ := e
  have eq := (h.entrance_grade read left).symm.trans lev
  rw [g,h.peak_birth] at eq
  exact ⟨d,read,g,eq,left.2⟩

theorem High.facts (e : h.High J i r) :
    ∃ d, h.unpack r = some (.inr d) ∧ d.group = .inl J ∧
      i + 1 + (h.base J.val + d.step) = 2*k+2 := by
  obtain ⟨⟨d,read,g⟩,lev,right⟩ := e
  have eq := h.exit_grade read right
  rw [g,h.peak_birth,lev] at eq
  exact ⟨d,read,g,eq⟩

variable (h)

theorem low_tint (u : h.Low J i r) (v : h.Low J i w) : h.shade r = h.shade w := by
  obtain ⟨a,f,ha,ea,ar⟩ := u.facts
  obtain ⟨b,e,hb,eb,bw⟩ := v.facts
  have bound := h.mouth_of f ha
  have low := (Scene.descends_iff f).mp u.2.2
  rw [ha] at low
  have tied : h.tied r = true := (h.tied_at bound).mpr low
  apply h.shade_of _ tied
  rw [same,h.chief_of f,h.chief_of e,ha,hb,ar,bw,show a.step = b.step by omega]
end GMP.Panels.FrozenChart
