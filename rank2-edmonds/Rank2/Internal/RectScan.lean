import Rank2.Internal.Ready

/-! Machine implementation of the rectangle scan and the
zero-defect branch. Each test handles four slots, even when a tree
edge is repeated or a root is its own parent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

open Forest (Tree)
open Surface
open Frag Prepared Bridge

variable {A : Wire} {d m h c w H : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Left m K} {C : Mid m K} {b : Right m K}
    {g : Gauge K} {z : Fin d → K} {T : Tree (Support.all m)} {x : A K}

def goal (a : Left m K) (C : Mid m K) (b : Right m K) (y : Both Flag (Point m) K) : Prop :=
  WitnessResult a C b y.1 y.2

def noWitness (m : ℕ) : Code A (Both Flag (Point m)) :=
  .pair (.flag false) (Scene.zero m)

theorem noWitness_ok (g : Gauge K) (x : A K) (h : Vanishes a C b (Support.all m) 0) :
    Yields g (noWitness m) x (goal a C b) (1+m*3) 2 := by
  have h₀ := Cost.table (p := fun _ : Fin m => (Code.lit false : Code A _))
    (v := (0 : Fin m → K)) (fun _ => Cost.lit g x false)
  rw [Fintype.card_fin] at h₀
  exact ⟨_,(Cost.flag g x false).pair h₀,Or.inl ⟨rfl,h⟩⟩

namespace Rect
variable {D : Viewed d m}

def slotsF (d : ℕ) (p : Fin m × Fin m) : Fin 4 → SiteAddr (Prepared d m) m :=
  ![.addr p.1,(parents d m).atIdx p.1,(parents d m).atIdx p.2,.addr p.2]

def trial (hd : 6 ≤ d) (p : Fin m × Fin m) : Code (Prepared d m) Flag :=
  Read.detect (fetch d m) (layout d m) (slotsF d p) (symbols d m) hd

def give (hd : 6 ≤ d) (p : Fin m × Fin m) : Viewed d m :=
  Read.produce (fetch d m) (layout d m) (slotsF d p) (symbols d m) hd

def fail (T : Tree (Support.all m)) (a : Left m K) (C : Mid m K) (b : Right m K)
    (p : Fin m × Fin m) :=
  ¬ Vanishes a C b (quartet p.1 (T.parent p.1) (T.parent p.2) p.2) 0

theorem addresses_ok (hp : Valid g h z T a C b) (p : Fin m × Fin m) :
    Addresses g (slotsF d p) (packet z T a C b)
      (slots p.1 (T.parent p.1) (T.parent p.2) p.2) := by
  intro i
  fin_cases i
  · exact (Cost.addr g (packet z T a C b) p.1).weaken (by decide) le_rfl
  · exact (hp.parents_ok.get p.1).weaken (by decide) le_rfl
  · exact (hp.parents_ok.get p.2).weaken (by decide) le_rfl
  · exact (Cost.addr g (packet z T a C b) p.2).weaken (by decide) le_rfl

theorem trial_ok (hp : Valid g h z T a C b) (hd : 6 ≤ d) (p : Fin m × Fin m) :
    Tests g (trial hd p) (packet z T a C b) (fail T a C b p)
      (Read.detectW 4 42) (Read.detectH 4 h) :=
  Read.detect_ok hp.fetch_ok hp.layout_ok (addresses_ok hp p) hp.symbols_ok hd hp.inj
    (slots_cover _ _ _ _) 0

theorem give_ok (hp : Valid g h z T a C b) (hd : 6 ≤ d) (p : Fin m × Fin m)
    (hf : fail T a C b p) :
    Yields g (give hd p) (packet z T a C b) (goal a C b)
      (Read.produceW m 4 42) (Read.produceH 4 h) :=
  Read.produce_ok hp.fetch_ok hp.layout_ok (addresses_ok hp p) hp.symbols_ok hd hp.inj
    (slots_cover _ _ _ _) hf

def core (D : Viewed d m) : Viewed d m :=
  .cond (checkLevel d m) (noWitness m) D

def coreW (m w : ℕ) := checkLevelW m+(1+(1+m*3+w))
def coreH (h H : ℕ) := max (checkH h) (max 2 H)

theorem core_ok (hp : Valid g h z T a C b) (hc : Clean T a C b)
    (hs : Safe T C b) (he : a = T.predicted C b)
    (hf : ¬Level (normal a C b) → Yields g D (packet z T a C b) (goal a C b) w H) :
    Yields g (core D) (packet z T a C b) (goal a C b) (coreW m w) (coreH h H) :=
  Yields.cond hp.checkLevel_ok
    (fun hd => (noWitness_ok g _ (hc.vanishes hs he hd 0)).weaken (Nat.le_add_right ..)
      (le_max_left _ _))
    (fun hd => (hf hd).weaken (Nat.le_add_left ..) (le_max_right _ _))

def scan (hd : 6 ≤ d) (D : Viewed d m) : Viewed d m := seek (trial hd) (give hd) (core D)

def scanW (m w : ℕ) :=
  (m*m)*(Read.detectW 4 42 + 1)+(Read.produceW m 4 42+coreW m w)
def scanH (h H : ℕ) := max (Read.detectH 4 h) (max (Read.produceH 4 h) (coreH h H))

theorem scan_ok (hp : Valid g h z T a C b) (hd : 6 ≤ d)
    (hs : Safe T C b) (he : a = T.predicted C b)
    (hf : Clean T a C b → ¬Level (normal a C b) →
      Yields g D (packet z T a C b) (goal a C b) w H) :
    Yields g (scan hd D) (packet z T a C b) (goal a C b) (scanW m w) (scanH h H) := by
  have hx (hn : ∀ p, ¬fail T a C b p) : Clean T a C b := by
    exact fun i j => not_not.mp (hn (i,j))
  unfold scan scanW scanH
  rw [show m*m = Fintype.card (Fin m × Fin m) by simp]
  refine Yields.seek (fun p => (trial_ok hp hd p).weaken le_rfl (le_max_left _ _)) ?_ ?_
  · exact fun p hh => (give_ok hp hd p hh).weaken (Nat.le_add_right ..)
      (le_max_of_le_right (le_max_left _ _))
  · exact fun hn => (core_ok hp (hx hn) hs he (hf (hx hn))).weaken (Nat.le_add_left ..)
      (le_max_of_le_right (le_max_right _ _))

end Rect
end Rank2.Internal

