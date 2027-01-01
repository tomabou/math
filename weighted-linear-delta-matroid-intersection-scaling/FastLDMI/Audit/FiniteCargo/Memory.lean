import FastLDMI.Audit.FiniteCargo.Fixed

/-! Uniform and existential bounds for the installed and updated cargo. -/

namespace FastLDMI.FiniteCargo
open LDMI LDMI.Check Global Global.Cache Pulse
noncomputable section

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [Field K] [DecidableEq K] {n L : ℕ} {r : Rig T I K n} {G : Cargo T I K}

omit [Fintype T] [Fintype I] [DecidableEq K] in
theorem absent (r : Rig T I K n) : Bounded r none := Or.inl rfl

theorem installed_limit (r : Rig T I K n) (X : Arbor.Store (Axes T I) K)
    (A : Mat (Axes T I) K) :
    Fixed r (max 2 r.axes.len + 1) (r.install X A).val :=
  fixed_install (by omega) (by omega) X A

theorem installed_length (r : Rig T I K n) (X : Arbor.Store (Axes T I) K)
    (A : Mat (Axes T I) K) (h : 2 ≤ r.axes.len) :
    Fixed r (r.axes.len + 1) (r.install X A).val :=
  fixed_install (by omega) (by omega) X A

theorem installed (r : Rig T I K n) (X : Arbor.Store (Axes T I) K)
    (A : Mat (Axes T I) K) :
    Bounded r (r.install X A).val :=
  (installed_limit r X A).bounded

theorem Bounded.adjust (h : Bounded r G) (Y : Arbor.Store (Axes T I) K)
    (m : Pulse (Finset (Axes T I)))
    (f : Chip T I n → Finset (Axes T I) → Shift (Axes T I) (Aux T I n) K)
    (a : ∀ q D y, (f q D y).val.1 = y.1) :
    Bounded r (r.adjust Y m f G).val := by
  obtain ⟨_,u,w,k⟩ := h.enlarge
  exact (k.adjust u w Y m f a).bounded

theorem Bounded.update (h : Bounded r G) (l : Finset T) (Y : Arbor.Store (Axes T I) K) :
    Bounded r (r.update l Y G).val := by
  obtain ⟨_,u,w,k⟩ := h.enlarge
  exact (k.update u w l Y).bounded

theorem Bounded.next (h : Bounded r G) (Y : Arbor.Store (Axes T I) K)
    (t : Finset T) (d : Finset I) :
    Bounded r (r.next Y t d G).val := by
  obtain ⟨_,u,w,k⟩ := h.enlarge
  exact (k.next u w Y t d).bounded

end
end FastLDMI.FiniteCargo
