import Rank2.Internal.Close

/-! Initial checks. A negative verdict returns the two offending
sites, or a tuple of seven sites to protect during transport. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag BoolMM

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {P : Code D (Data d m)} {i j p q x y t v k : Fin m} {u : Bool}
    {A : Mid m K}

abbrev Receipt (m : ℕ) := Both Flag (Both Flag (Plan.Sites m))

def Verdict (A : Mid m K) (k : Fin m) (W : Cells m K) (e : Receipt m K) :=
  if e.1 then
    if e.2.1 then Draft W (leaves k) e.2.2 else Bad W (leaves k) (e.2.2 0) (e.2.2 1)
  else Accepted A k

def report (u r : Bool) (a b c d e f h : SiteAddr D m) : Code D (Receipt m) :=
  .pair (.flag u) (.pair (.flag r) (.tab ![a,b,c,d,e,f,h]))

def done (o : Fin m) : Code D (Receipt m) :=
  report false false (.addr o) (.addr o) (.addr o) (.addr o) (.addr o) (.addr o) (.addr o)

def abort (i j : Fin m) : Code D (Receipt m) :=
  report true false (.addr i) (.addr j) (.addr i) (.addr j) (.addr i) (.addr j) (.addr i)

theorem report_ok {a c e f l n r : SiteAddr D m}
    (u s : Bool) (ha : At g a X i) (hc : At g c X j) (he : At g e X p)
    (hf : At g f X q) (hl : At g l X x) (hn : At g n X y) (hr : At g r X t) :
    Cost g (report u s a c e f l n r) X (u,s,names i j p q x y t) 128 0 := by
  have H : ∀ q' : Tag, Cost g (![a,c,e,f,l,n,r] q') X (names i j p q x y t q') 16 0 := by
    intro q'
    fin_cases q'
    · exact ha
    · exact hc
    · exact he
    · exact hf
    · exact hl
    · exact hn
    · exact hr
  have ht := Cost.table (I := Tag) (B := AddrV m) (p := ![a,c,e,f,l,n,r])
    (v := names i j p q x y t) H
  exact (Cost.flag g X u).pair ((Cost.flag g X s).pair ht)

theorem done_ok (g : Gauge K) (X : D K) (o : Fin m) (ha : Accepted A k) (W : Cells m K) :
    Yields g (done o) X (Verdict A k W) 128 0 :=
  ⟨_,report_ok false false (at_const ..) (at_const ..) (at_const ..)
    (at_const ..) (at_const ..) (at_const ..) (at_const ..),ha⟩

theorem abort_ok (g : Gauge K) (X : D K) (A : Mid m K) (hb : Bad W (leaves k) i j) :
    Yields g (abort i j) X (Verdict A k W) 128 0 :=
  ⟨_,report_ok true false (at_const ..) (at_const ..) (at_const ..)
    (at_const ..) (at_const ..) (at_const ..) (at_const ..),hb⟩

def Tint (W : Cells m K) (V : Set (Fin m)) (u : Bool) (i _ j : Fin m) :=
  i ∈ V ∧ j ∈ V ∧ Color W u i j

def tint (P : Code D (Data d m)) (u : Bool) (i j : Fin m) :=
  both (there P i) (both (there P j) (color P u i j))

def seekTint (P : Code D (Data d m)) (u : Bool) (o : Fin m) : Code D (BoolMM.Result m) :=
  seek (fun p : Fin m × Fin m => tint P u p.1 p.2)
    (fun p => word true p.1 o p.2) (word false o o o)

def seekW (m : ℕ) := m*m*(time+1)+4

theorem View.tint_ok (hv : View g b h P X z V v W) (u : Bool) (o : Fin m) :
    Yields g (seekTint P u o) X (Found (Tint W V u)) (seekW m) (peak h) := by
  unfold seekTint seekW
  rw [show m*m = Fintype.card (Fin m × Fin m) by simp]
  refine Yields.seek (T := fun p => Tint W V u p.1 o p.2)
    (fun p => ((hv.at_ok p.1).both ((hv.at_ok p.2).both (hv.color_ok u p.1 p.2))).weaken
      (by unfold time; omega) (by unfold peak; omega)) ?_ ?_
  · intro p he
    exact ⟨_,(word_ok ..).weaken le_rfl (Nat.zero_le _),fun _ => he,by simp⟩
  · intro hn
    exact ⟨_,(word_ok ..).weaken le_rfl (Nat.zero_le _),by simp,fun _ i _ j => hn (i,j)⟩

end Rank2.Internal.Star.Panel
