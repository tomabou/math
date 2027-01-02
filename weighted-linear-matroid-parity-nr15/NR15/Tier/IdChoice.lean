import NR53.FirecrestShortest
import NR53.ExtractGain
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Rack.Loom
open Finset Matrix Ordinary Skew Fan Route
variable {F I : Type} [Field F] {x : Loom F} {d : Fan I (Fin x.a) (Fin x.h)}
  {B : Matrix I I F} {m : Format I (Key (Fin x.a) (Fin x.h)) F B x.2.1}
  {o : x.Index d} {a : ArrayFor d (Fin x.c) x.tray}
  {y : Answer}


theorem Index.length_two (o : x.Index d) {T : Selection x.r}
    (s : (loose x.r x.k \ T).card = 2)
    (h : T ⊆ loose x.r x.k)
    (b : Completed (content x.tray) (x.set y) T) :
    x.length y + 1 = 2*((x.picked y).ncard + (x.pureChoices y).ncard) := by
  have v : 2*(x.set y).card + T.card = x.r := b.2
  have q : 2*(givenPairs x.p x.k).card + (loose x.r x.k).card = x.r := x.sized.tall
  have w := card_sdiff_add_card_eq_card h
  have l := card_sdiff_add_card_inter (x.set y) (givenPairs x.p x.k)
  have r := card_sdiff_add_card_inter (givenPairs x.p x.k) (x.set y)
  rw [inter_comm] at r
  rw [← o.insert_exact y]
  unfold length distance
  omega

variable [DecidableEq F] [Fintype I] [DecidableEq I]

def report (x : Loom F) := (HI.first F).run x.state

structure Nearest (a : ArrayFor d (Fin x.c) x.tray) (B : Matrix I I F) (y : Answer) :
    Prop extends Offered a B y where
  two : (loose x.r x.k \ x.left y).card = 2
  fewest : ∀ {C : Set (Fin x.a)} {G : Set (Fin x.c)}, Arraying.allowed d C →
    NonsingularOn B (a.root G C (x.left y)) →
    (x.picked y).ncard + (x.pureChoices y).ncard ≤ C.ncard + G.ncard

theorem Describes.success (v : Describes x d o a m) (alt : Alt B)
    (p : 0 < x.r) (b : x.report.1 ≤ x.r) : Nearest a B x.one := by
  have t : Valid x.state := valid x.tray x.sized
  have e : Len.Report x.state x.r x.report := (HI.first F).ok x.state t p
  have w := (e.hit b).1
  have l : x.left x.one ⊆ loose x.r x.k := by
    have l : x.left x.one ⊆ singles (program x.tray) := w.2.1
    rwa [loose_mask] at l
  have g : (loose x.r x.k \ x.left x.one).card = 2 := by
    have l : (singles (program x.tray) \ x.left x.one).card = 2 := w.2.2
    rwa [loose_mask] at l
  have u : Completed (content x.tray) (x.set x.one) (x.left x.one) := w.1
  have f := (v.tagged.wired alt).choices u l
  obtain ⟨j,c⟩ := v.output x.one
  dsimp only at f
  rw [j,c] at f
  refine ⟨⟨l,f.1,f.2⟩,g,?_⟩
  intro C G y r
  obtain ⟨z,_,a₁,a₂,k,_⟩ := v.realize alt l y r
  have d : Augment x.state.1.matrix (x.state.1.decode x.state.2.1)
      (singles x.state) (x.set z) (x.left x.one) := by
    have g₁ : singles x.state = loose x.r x.k := loose_mask x.tray
    exact ⟨k,by rw [g₁]; exact l,by rw [g₁]; exact g⟩
  have h := (e.hit b).2.le.trans (e.lower _ _ d)
  change distance (x.baseInput.decode x.start.1) (x.set x.one) ≤
    distance (x.baseInput.decode x.start.1) (x.set z) at h
  rw [show x.baseInput.decode x.start.1 = givenPairs x.p x.k from given_mask x.tray] at h
  have h₁ : x.length x.one ≤ x.length z := h
  have h₂ := o.length_two g l k
  rw [a₁,a₂] at h₂
  have h₃ := o.length_two g l u
  omega

theorem Describes.failure (v : Describes x d o a m) (alt : Alt B)
    (p : 0 < x.r) (b : x.r < x.report.1) :
    ∀ T, a.reaches B T → x.s ≤ T.card := by
  have t : Valid x.state := valid x.tray x.sized
  have e : Len.Report x.state x.r x.report := (HI.first F).ok x.state t p
  have l : x.left x.state.2 = loose x.r x.k := loose_mask x.tray
  have r := v.decode alt l.le t (e.complete t le_rfl b)
  intro T u
  rw [← loose_count x, ← l]
  exact r.2.2.2 T u

theorem paid_report {J : Type*} (x : J → Loom F) (h : ∀ i, 0 < (x i).r) :
    Paid F x (fun i => (x i).report) (fun i => HI.runTime (x i).baseInput) := by
  have l := HI.load_bound (fun i => (x i).state)
  have u := prepared x l.budget (fun i => ⟨l.rows i,l.cols i,l.box i⟩)
  exact u.seq (HI.paid_first _ (fun i => valid (x i).tray (x i).sized) h)

end NR53.Rack.Loom
