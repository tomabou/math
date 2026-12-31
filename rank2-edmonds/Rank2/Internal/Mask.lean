import Rank2.Internal.Counters
import Rank2.Internal.Trail

/-! Supports as flags and random-access adjacency matrices. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

abbrev Mask (m : ℕ) := Table (Fin m) Flag
abbrev Track (m : ℕ) := Table (Fin m) (Addr (Fin m))
abbrev Edges (m : ℕ) := Table (Fin m) (Mask m)
abbrev AddrV (m : ℕ) := Addr (Fin m)
abbrev SelectV (A : Wire) (m : ℕ) := Code A (AddrV m)

variable {m k w h w' h' : ℕ} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {o u v : Fin m} {S : Set (Fin m)} {σ f : Fin m → Fin m} {r : Fin m → ℕ}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {D : Wire} {x : D K}

def adj (G : Web (Fin m) A) (v : Fin m) := included {u | G.edge v u}

@[simp] theorem mem_adj : adj G v u = true ↔ G.edge v u := mem_included .. 

omit [DecidableEq K] in
theorem low_mask (g : Gauge K) (S : Set (Fin m)) : Low g 0 (Mask m) (included S) :=
  fun _ => trivial

omit [DecidableEq K] in
theorem low_track (g : Gauge K) (f : Fin m → Fin m) : Low g 0 (Track m) f :=
  fun _ => trivial

omit [DecidableEq K] in
theorem low_adj (g : Gauge K) (G : Web (Fin m) A) : Low g 0 (Edges m) (adj G) :=
  fun _ _ => trivial

theorem write_mask (S : Set (Fin m)) (u : Fin m) :
    Function.update (included S) u true = included (insert u S) := by
  ext x
  by_cases h : x = u
  · subst x; simp
  · apply Bool.eq_iff_iff.mpr; simp [h]

theorem erase_mask (S : Set (Fin m)) (u : Fin m) :
    Function.update (included S) u false = included (S \ {u}) := by
  ext x
  by_cases h : x = u
  · subst x; apply Bool.eq_iff_iff.mpr; simp
  · apply Bool.eq_iff_iff.mpr; simp [h]

theorem read_mask {p : Code D (Mask m)} {q : SelectV D m}
    (hp : Cost g p x (included S) w h) (hq : Cost g q x u w' h') :
    Tests g (p.read q) x (u ∈ S) (w+(w'+1)) (max h h') :=
  Tests.make (hp.read hq) (mem_included ..)

theorem at_mask {p : Code D (Mask m)} (hp : Cost g p x (included S) w h) (u : Fin m) :
    Tests g (p.atIdx u) x (u ∈ S) (w+2) h :=
  Tests.make (hp.get u) (mem_included ..)

theorem tab_mask {p : Fin m → Code D Flag}
    (hp : ∀ u, Tests g (p u) x (u ∈ S) w h) :
    Cost g (.tab p) x (included S) (m*(w+2)) h := by
  simpa only [Fintype.card_fin] using
    Cost.table (v := included S) (fun u => (hp u).flag _ (mem_included S u))

def emptyMask (m : ℕ) : Code D (Mask m) := .tab (fun _ => .flag false)
def identity (m : ℕ) : Code D (Track m) := .tab .addr

theorem empty_ok (g : Gauge K) (x : D K) (m : ℕ) :
    Cost g (emptyMask m) x (included ∅) (m*3) 0 :=
  tab_mask (w := 1) (fun u => Tests.make (Cost.flag g x false) (by simp))

theorem identity_ok (g : Gauge K) (x : D K) (m : ℕ) :
    Cost g (identity m) x id (m*3) 0 := by
  have h := Cost.table (I := Fin m) (B := AddrV m) (v := fun i => i) (fun u : Fin m => Cost.addr g x u)
  rw [Fintype.card_fin] at h; exact h

theorem tab_track {p : Fin m → SelectV D m}
    (hp : ∀ u, Cost g (p u) x (f u) w h) : Cost g (.tab p) x f (m*(w+2)) h := by
  simpa only [Fintype.card_fin] using Cost.table (I := Fin m) (B := AddrV m) (p := p) (v := f) hp

def Ordered (p : Priority G) (σ : Fin m → Fin m) := ∀ i, p.rank (σ i) = i.val

theorem Ordered.surj {p : Priority G} (h : Ordered p σ) : Function.Surjective σ :=
  Finite.surjective_of_injective (fun i j he =>
    Fin.ext ((h i).symm.trans ((congrArg _ he).trans (h j))))

theorem Trail.finish (h : Trail G o m S σ f r) :
    ∃ p : Priority G, p.root = o ∧ p.parent = f ∧ Ordered p σ := by
  have hs (x) : x ∈ S := by rw [h.complete]; trivial
  have hf (x) (hn : x ≠ o) := h.first x (.inr (.inl (hs _))) hn
  let p : Priority G := {
    root := o, rank := r, parent := f
    inj := fun x y he => h.distinct le_rfl x (hs _) y (hs _) he
    step := fun x hn => ⟨h.step x (hs _) hn,(hf x hn).2.1⟩
    least := fun x y hn he => (hf x hn).2.2 y (hs _) he }
  exact ⟨p,rfl,rfl,fun i => (h.slot i i.isLt).2⟩

end Rank2.Internal.Cut

