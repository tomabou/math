import NR53.PetrelKeysIndex
import NR53.InitLabPeriodMultiple
import NR53.RedstartOutput
import NR53.MerlinTagBoth
import NR53.WatchCharge
import NR53.KiteResolve
import NR53.MerlinScaleLength

/-! A selected real label has an actual source. Every virtual label identifies one active pin, and no pin occurs twice. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stamp
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
open Phys.Bands.Level
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
variable {c : Stock F} {J K : Finset (Fin (m+n))} {M : Set (Fin n)}
  {E : G → Set (Fin n)} {V : G → Tagged F (Fin n) (Fin (m+n))}
  {id : Fin m} {w b : ℤ} {x y : Ext F (Fin n → F)}

section

structure Permitted (t₁ : Palette n m) (root : Fin n → Fin n) (mark : Mem Bool)
    (L : Set (Fin n)) (J : Finset (Fin (m+n))) : Prop where
  real : ∀ id : Fin m, id.castAdd n ∈ J → ∃ j, t₁.role j = some id
  cut : ∀ i, Virtual.tag m i ∈ J → root i ∈ L ∧ mark (root i).val = true
  once : ∀ i, Virtual.tag m i ∈ J → ∀ j, Virtual.tag m j ∈ J → root i = root j → i = j

variable {mark : Mem Bool}

theorem empty : Permitted t₁ root mark L ∅ :=
  ⟨by simp,by simp,by simp⟩

theorem both (a : Permitted t₁ root mark M J)
    (u : M ⊆ L) (b : Permitted t₁ root mark (L \ M) K) :
    Permitted t₁ root mark L (J ∪ K) := by
  refine ⟨fun i h => (mem_union.mp h).elim (a.real i) (b.real i),?_,?_⟩
  · intro i h
    rcases mem_union.mp h with e|e
    · exact ⟨u (a.cut _ e).1,(a.cut _ e).2⟩
    exact ⟨(b.cut _ e).1.1,(b.cut _ e).2⟩
  intro i v j w e
  rcases mem_union.mp v with v|v <;> rcases mem_union.mp w with w|w
  · exact a.once _ v _ w e
  · exact ((b.cut _ w).1.2 (e ▸ (a.cut _ v).1)).elim
  · exact ((b.cut _ v).1.2 (e.symm ▸ (a.cut _ w).1)).elim
  · exact b.once _ v _ w e

def Valid (t₁ : Palette n m) (root : Fin n → Fin n) (mark : Mem Bool)
    (L : Set (Fin n)) (A : Tagged F (Fin n) (Fin (m+n))) :=
  ∀ ⦃J w b x y⦄, A J w b x y → Permitted t₁ root mark L J

end

/-! Union over disjoint physical blocks conserves the origin and the one-choice-per-pin bound. -/
section
variable {mark : Mem Bool}

theorem assemble (a : ∀ k ∈ S, Valid t₁ root mark (E k) (V k))
    (d : S.PairwiseDisjoint E) (u : ∀ k ∈ S, E k ⊆ L) :
    Valid t₁ root mark L (Use V S) := by
  intro J w b x y p
  induction p generalizing L with
  | empty => exact empty
  | @take S k w b v e x y z t J K h m rest ih =>
    refine both (a _ h m) (u _ h) (ih (fun j s => a j s.1)
      (fun _ s _ t n => d s.1 t.1 n) ?_)
    intro j s i g
    exact ⟨u _ s.1 g,Set.disjoint_left.mp (d s.1 h s.2) g⟩

theorem session (e : a.Splits B L) (g : B.Inside s j L P)
    (v : ∀ k ∈ centers B.pin L, Valid t₁ root mark (B.cell k) (Q k)) :
    Valid t₁ root mark L (a.session B j L Q) := by
  rw [e.mounted]
  rintro _ _ _ _ _ ⟨_,_,q,_,_⟩
  refine assemble v ?_ (fun k h => g.subset k h) q
  intro i _ j _ h
  exact Set.disjoint_left.mpr fun _ z t =>
    h ((Eq.symm (show B.pin _ = i from z)).trans t)

end

/-! Every ID recovered through an archived branch names a genuine bottom pair. -/
section
variable {α : Fin n → Fin m → Prop} {O : Inventory F (Fin m) n}
  {A₀ : Tagged F (Fin n) (Fin m)} {W : Fin n → Tagged F (Fin n) (Fin m)}
  {C₀ : Set (Fin n)}

def Genuine (t₁ : Palette n m) (A₀ : Tagged F (Fin n) (Fin m)) :=
  ∀ ⦃J w b x y⦄, A₀ J w b x y → ∀ k ∈ J, ∃ j, t₁.role j = some k

theorem many (h : ∀ k ∈ C₀, Genuine t₁ (W k)) : Genuine t₁ (Use W C₀) := by
  intro J w b x y p
  induction p with
  | empty => simp
  | take e r _ ih =>
    intro k w
    exact (mem_union.mp w).elim (h _ e r k) (ih (fun i g => h i g.1) k)

theorem archive (z : ∀ i k, α i k → t₁.role i = some k) (a : Badge α O s p u j L A₀) :
    Genuine t₁ A₀ := by
  induction a with
  | @leaf p u j L A₀ g v l k nm eqn =>
    rw [eqn]
    rintro _ _ _ _ _ (⟨rfl,_⟩|⟨rfl,_⟩)
    · simp
    intro i h
    rw [mem_singleton.mp h]
    exact ⟨_,z _ _ nm⟩
  | @high p u j L A₀ B t Q _ _ _ _ _ _ _ _ _ _ _ _ back _ ih =>
    intro _ _ _ _ _ q
    obtain ⟨_,⟨_,_,r⟩,_⟩ := back q
    exact many ih r

end

/-! Re-embedding the stored original labels cannot create virtual tags. -/
theorem real_only (p : ∀ k ∈ J, ∃ id : Fin m, id.castAdd n = k ∧ ∃ j, t₁.role j = some id) :
    Permitted t₁ root c.virtual L J := by
  have v (i) (h : Virtual.tag m i ∈ J) : False := by
    obtain ⟨k,b,_⟩ := p _ h
    have z : k.val = m+i.val := congrArg Fin.val b
    omega
  refine ⟨?_,fun _ h => (v _ h).elim,fun _ h => (v _ h).elim⟩
  intro i h
  obtain ⟨k,b,s⟩ := p _ h
  have l : k = i := Fin.ext (congrArg (fun a : Fin (m+n) => a.val) b)
  rwa [← l]

theorem small {A₀ : Tagged F (Fin n) (Fin m)} (h : ShortCard c t₁ γ s p u j L H A₀) :
    Valid t₁ root c.virtual L (extendIds A₀) := by
  obtain ⟨α,v,o,y⟩ := h.mark
  rintro _ _ _ _ _ ⟨J,rfl,w⟩
  apply real_only
  intro k g
  obtain ⟨i,e,rfl⟩ := mem_map.mp g
  exact ⟨i,rfl,archive o y w i e⟩

/-! Two-axis chains have just one bottom name. Pull it through every open frame. -/
theorem binary {i₀ : Fin n} (w : TaggedTree t₁ γ s p u j L A)
    (g : TwoAxes L) (e : i ∈ L) (y : savedName (u i) j.val 0 = i₀.val)
    (k : t₁.role i₀ = some id) :
    Valid t₁ root c.virtual L A := by
  induction w with
  | @flat p u j L z q =>
    rw [savedName,ite_eq_left (z i e).symm,Fin.val_inj] at y
    subst i₀
    rw [Palette.terminal,k]
    rintro _ _ _ _ _ (⟨rfl,_⟩|⟨rfl,_⟩)
    · exact empty
    apply real_only
    intro l u
    exact ⟨id,(mem_singleton.mp u).symm,_,k⟩
  | @high p u j L B a t P Q h _ ih =>
    apply session h.split h.inside
    intro b v
    have r := h.binary g v
    have y₀ : i ∈ B.cell b := r.symm ▸ e
    exact ih b v (by rwa [r]) y₀ ((bottom_before h.points e y₀).symm.trans y)

/-! The lowest cell of a compressed card has the recorded pin. A nonempty choice names exactly one virtual tag. -/
theorem saved_root (h : LongCard c t₁ s p u j L)
    (a : ∀ i ∈ L, savedName (u i) j.val 0 = (root i).val) (e : i ∈ L) :
    root i = j := by
  obtain ⟨t,_,g⟩ := h.full
  have z : (u i).2.1 = 1 := (g i e).height
  refine Fin.ext ((a i e).symm.trans ?_)
  rw [savedName,z,ite_eq_right (by decide : 0 ≠ 1),(g i e).cells 0 (by omega)]
  simp [virtualPile,Pile.add,blankPile]

theorem compressed (h : LongCard c t₁ s p u j L)
    (a : ∀ i ∈ L, savedName (u i) j.val 0 = (root i).val) :
    Valid t₁ root c.virtual L (Virtual.tagged F m p s j L) := by
  rintro _ _ _ _ _ (⟨rfl,_⟩|⟨i,d,_,rfl,_⟩)
  · exact empty
  have w (k) (y : Virtual.tag m k ∈ ({Virtual.tag m i} : Finset (Fin (m+n)))) :
      k = i := Virtual.tag_inj m n (mem_singleton.mp y)
  refine ⟨?_,?_,fun _ e _ f _ => (w _ e).trans (w _ f).symm⟩
  · intro k e
    have : k.val = m+i.val := congrArg Fin.val (mem_singleton.mp e)
    omega
  intro k e
  rw [w _ e,saved_root h a d]
  exact ⟨h.held,h.dummy⟩

/-! At each opening the child pin agrees with the bottom name already stored in the parent. -/
theorem origin (e : Produced c t₁ γ s H p u j L A)
    (y : ∀ i ∈ L, savedName (u i) j.val 0 = (root i).val) :
    Valid t₁ root c.virtual L A := by
  induction e with
  | ordinary h v r =>
    obtain ⟨i,k,l,z,_⟩ := v
    exact binary r h r.certified.shelf.held l z
  | compressed h => exact compressed h y
  | archived h => exact small h
  | @opened p u j L B a t P Q _ _ h _ ih =>
    apply session h.split h.inside
    intro k g
    apply ih k g
    intro i f
    have w := h.inside.subset _ g f
    exact (bottom_before h.points w f).symm.trans (y i w)

/-! Combine all issued branches, retaining only the physical bottom-name agreement on the participating axes. -/
section
variable {δ : ℝ} {p₀ : Recovery.Book.Solver F} {q : Cabinet F}

theorem issued [Fintype U] (b : Stock.Multiple δ p₀ H N D c q t₁ γ R S V)
    (y : ∀ i, R.ofAxis i ∈ S →
      savedName (piles n q i) (Wedge.home R i).val 0 = (root i).val) :
    Valid t₁ root c.virtual {i | R.ofAxis i ∈ S} (Use V S) := by
  let f (k : G) := {i | R.ofAxis i = k}
  apply assemble (E:=f)
  · intro k a
    apply origin (b.data k a)
    intro i h
    have e : R.ofAxis i = k := h
    simpa only [Wedge.home,e] using y i (e.symm ▸ a)
  · intro k _ l _ v
    exact Set.disjoint_left.mpr (fun i a b => v ((Eq.symm (show R.ofAxis i = k from a)).trans b))
  intro k a i h
  exact show R.ofAxis i ∈ S from (show R.ofAxis i = k from h).symm ▸ a

end

/-! Charge each selected virtual tag to its pin and each selected original tag to one of the two monitored sets. -/
section
open NR53.Interval Extra Ordinary Substitute.Pool Recovery.Extract
open scoped symmDiff
variable {J₀ J₁ E₀ E₁ Z : Selection m} {mark : Mem Bool}
  {l : Answer} {r₀ : ℕ} {e : ↥(chosen r₀ l.2) → Fin n}
  {z : Recovery.Extract.Readout F} {o : NR53.Interval.Request F}
  {Ω : Form F (Fin n → F)} {β : ℝ}

def pins (root : Fin n → Fin n) (mark : Mem Bool) :=
  univ.filter (fun i => root i = i ∧ mark i.val = true)

theorem Permitted.bound (u : Permitted t₁ root mark L J)
    (fixed : ∀ i, root (root i) = root i)
    (cover : ∀ i k, t₁.role i = some k → k ∈ E₀ ∨ k ∈ E₁)
    (q : J₁ = J₀ ∆ front m n J) :
    J.card ≤ mismatch J₀ J₁ E₀ + mismatch J₀ J₁ E₁ + (pins root mark).card := by
  have a : (back m n J).card ≤ (pins root mark).card := by
    apply card_le_card_of_injOn root
    · intro i g
      exact mem_filter.mpr ⟨mem_univ _,fixed _,(u.cut i ((back_iff J i).mp g)).2⟩
    exact fun i f j g => u.once i ((back_iff J i).mp f) j ((back_iff J j).mp g)
  rw [Mark.parts J]
  refine Nat.add_le_add ?_ a
  let S (E : Selection m) := (J₀ ∩ E) ∆ (J₁ ∩ E)
  have v : front m n J ⊆ S E₀ ∪ S E₁ := by
    intro k e
    obtain ⟨i,h⟩ := u.real k ((front_iff J k).mp e)
    have w (D : Selection m) (s : k ∈ D) : k ∈ S D := by
      simp only [S,q,mem_symmDiff,mem_inter,s,and_true,e]
      tauto
    exact mem_union.mpr ((cover i k h).imp (w _) (w _))
  refine (card_le_card v).trans ((card_union_le ..).trans ?_)
  simp only [S,card_diff,mismatch,le_refl]

/-! The ordinary and virtual masks stay in one output. The real prefix is exactly the symmetric difference of the input and output selections. -/
theorem Permitted.tags (u : Permitted t₁ root mark L (chosen (m+n) z.1.2.2.2))
    (fixed : ∀ i, root (root i) = root i)
    (cover : ∀ i k, t₁.role i = some k → k ∈ E₀ ∨ k ∈ E₁)
    (v : Residual k o (m+n) r₀ l R S e p s Ω V t₁.keys.fee z) :
    usedLabels (m+n) z.1 ≤ mismatch (chosen m l.1) Z E₀ +
      mismatch (chosen m z.2.1) Z E₀ + mismatch (chosen m l.1) (chosen m z.2.1) E₁ +
        (pins root mark).card := by
  have h : chosen m z.2.1 = chosen m l.1 ∆ front m n (chosen (m+n) z.1.2.2.2) := by
    rw [Mark.real_prefix]
    exact v.2.2.1 m (Nat.le_add_right ..)
  exact (u.bound fixed cover h).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (triangle _ _ _ _) _) _)

/-! The label count in the actual readout is bounded by entry and exit errors, private changes, and available cut pins. -/
section
variable {p₀ : Recovery.Book.Solver F} {q : Cabinet F} {δ : ℝ} {C₀ : ℕ}
  {B₀ : ℕ} {a₀ : Stock.Launch F}

theorem actual [Fintype U] (d : Stock.Multiple δ p₀ H N D c q t₁ γ R S V)
    (y : ∀ i, R.ofAxis i ∈ S →
      savedName (piles n q i) (Wedge.home R i).val 0 = (root i).val)
    (fixed : ∀ i, root (root i) = root i)
    (cover : ∀ i k, t₁.role i = some k → k ∈ E₀ ∨ k ∈ E₁)
    (v : Residual k o (m+n) r₀ l R S e p s Ω V t₁.keys.fee z) :
    usedLabels (m+n) z.1 ≤ mismatch (chosen m l.1) Z E₀ +
      mismatch (chosen m z.2.1) Z E₀ + mismatch (chosen m l.1) (chosen m z.2.1) E₁ +
        (pins root c.virtual).card := by
  obtain ⟨_,_,h,_⟩ := v.2.2.2.2.1.2
  exact (issued d y h).tags fixed cover v

theorem watched [Fintype U] (d : Stock.Multiple δ p₀ H N D c q t₁ γ R S V)
    (y : ∀ i, R.ofAxis i ∈ S →
      savedName (piles n q i) (Wedge.home R i).val 0 = (root i).val)
    (fixed : ∀ i, root (root i) = root i)
    (cover : ∀ i k, t₁.role i = some k → k ∈ E₀ ∨ k ∈ E₁)
    (v : Residual k o (m+n) r₀ l R S e p s Ω V t₁.keys.fee z)
    (h : (pins root c.virtual).card ≤ B₀)
    (left : mismatch (chosen m l.1) Z E₀ < B₀)
    (end₀ : mismatch (chosen m z.2.1) Z E₀ < B₀)
    (fee : mismatch (chosen m l.1) (chosen m z.2.1) E₁ ≤
      (chosen r₀ l.2).card-(chosen r₀ z.2.2).card)
    (u : (chosen r₀ l.2).card-(chosen r₀ z.2.2).card < B₀) :
    usedLabels (m+n) z.1 ≤ 4*B₀ := by
  have r := actual (Z:=Z) d y fixed cover v
  omega

end

end

end NR53.Branched.Rescan.Period.Stamp
