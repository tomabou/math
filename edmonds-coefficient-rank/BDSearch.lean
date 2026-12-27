import BDReduction

/-!
# A single center for every objective of bounded degree

Use any regular, small grid step increasing the number of nonzero
observations. The search does not use an objective. At a terminal center
the translated small grid hits every nonzero objective of the prescribed
degree. This works for any tie breaking rule.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank
variable {F : Type} [Field F] {d n base L r : ℕ} {s : Budget d}
  {D : Data d n F} {x z : Point n F} {grid : Finset F}

def Small (L : ℕ) (grid : Finset F) (x : Point n F) : Prop :=
  ∃ T : Finset (Fin n), T.card < L ∧ Grid grid T x

def Rise (s : Budget d) (L : ℕ) (grid : Finset F) (D : Data d n F) (x : Point n F) : Prop :=
  Small L grid x ∧ Reg D x ∧ score s D < score s (change D x)

def Saturated (s : Budget d) (L : ℕ) (grid : Finset F) (D : Data d n F) : Prop :=
  ¬ ∃ x, Rise s L grid D x

inductive Journey (s : Budget d) (L : ℕ) (grid : Finset F) :
    Data d n F → Point n F → ℕ → Prop where
  | stop {D} : Saturated s L grid D → Journey s L grid D 0 0
  | step {D u v l} : Rise s L grid D u → Journey s L grid (change D u) v l →
      Journey s L grid D (u+v) (l+1)

theorem Journey.endpoints (j : Journey s L grid D z r) :
    Reg D z ∧ Saturated s L grid (change D z) ∧ score s D + r ≤ score s (change D z) := by
  induction j with
  | stop stop => simpa using stop
  | @step A u v l up _ ih =>
    obtain ⟨ok,sat,bnd⟩ := ih
    refine ⟨(up.2.1.translate_iff v).mpr ok,?_⟩
    rw [change_add up.2.1 ok]
    exact ⟨sat,by have := up.2.2; omega⟩

theorem Journey.length (j : Journey s L grid D z r) : r ≤ count s n :=
  (Nat.le_add_left _ _).trans (j.endpoints.2.2.trans (score_le _ _))

lemma hit_translate (ok : Reg D z) (g : Block d n F → F) (x : Point n F) :
    Hit D g (z+x) ↔ Hit (change D z) (fun M => g (translated D z M)) x := by
  unfold Hit
  rw [ok.translate_iff]
  constructor
  · rintro ⟨hx,ne⟩
    exact ⟨hx,by rwa [ok.translate hx] at ne⟩
  · rintro ⟨hx,ne⟩
    exact ⟨hx,by rwa [ok.translate hx]⟩

variable [Infinite F]

theorem Saturated.hits (sat : Saturated s L grid D) (cover : Covers s base L)
    (big : limit s n base < grid.card) {g : Block d n F → F} (deg : Fits base g)
    (a : Hit D g x) : ∃ y : Point n F, Small L grid y ∧ Hit D g y := by
  obtain ⟨T,lt,_,f,mon,_,w,on,hit⟩ := small_alive cover deg a
  have dh : Fits (height s base) f := by
    rcases mon with rfl | ⟨b,_,rfl⟩
    · exact deg.up (le_max_left _ _)
    · exact (b.fits D).up (b.deg_le base)
  obtain ⟨t,k,_,p⟩ := vary_complement s dh (z := w) (w := 0) (by rwa [add_zero])
  rw [add_zero] at p
  have alg := (keeps_along s D base).and (dh.along D)
  obtain ⟨y,ys,ky,hy⟩ := alg.grid big (on.smul t) ⟨k,p⟩
  have sm : Small L grid y := ⟨T,lt,ys⟩
  rcases mon with rfl | ⟨b,miss,rfl⟩
  · exact ⟨y,sm,hy⟩
  · exact (sat ⟨y,sm,hy.1,ky.grow miss hy⟩).elim

def Hitter (D : Data d n F) (base L : ℕ) (grid : Finset F) (z : Point n F) : Prop :=
  ∀ g : Block d n F → F, Fits base g →
    ((∃ x, Hit D g x) ↔ ∃ y, Small L grid y ∧ Hit D g (z+y))

theorem Journey.hits (j : Journey s L grid D z r) (cover : Covers s base L)
    (big : limit s n base < grid.card) : Hitter D base L grid z := by
  obtain ⟨ok,sat,_⟩ := j.endpoints
  intro g deg
  constructor
  · rintro ⟨u,good⟩
    have h := (hit_translate ok g (u-z)).mp (by rwa [add_sub_cancel])
    obtain ⟨y,sm,hy⟩ := sat.hits cover big (deg.translate D z) h
    exact ⟨y,sm,(hit_translate ok g y).mpr hy⟩
  · rintro ⟨y,_,hy⟩
    exact ⟨_,hy⟩

end BoundedRank
