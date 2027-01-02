import NR15.Mast.Record
import NR53.RibbonWalk
import NR53.LevelExtent
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mast

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset
open NR53.Phys NR53.Front NR53.Phys.Bands NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched.Rescan.Period
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n r t : ℕ}
  {p s π : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {a : Fin n → Fin n} {x : Cabinet F}
  {z : Roll.Layer F} {T : Fin n → FamilyOut F (Fin n)} {b₀ : Replace.Packet F} {e : ℕ}

namespace At
variable (q : At x r h L j)
include q

theorem nextAt (c : Level.Own x n ∧ Ordered n x) (u : d.Points h L)
    (m : d.Inside s j L P) (t : k ∈ centers d.pin L) :
    At x (r+1) d.old (part d.pin k) k := by
  have h₁ : k ∈ Level.cell x r j := q.site ▸ t.1
  have h₂ : k ∈ Level.cell x (r+1) k :=
    ⟨q.bound u _ t.1,(q.step u _ t.1).trans (congrArg Fin.val t.2)⟩
  have sub := branch_eq u m t
  constructor
  · rw [(Level.layers c.1 c.2 r).part h₁ h₂,Level.children,← q.site,← sub]
    ext i
    change (i ∈ L ∧ (Pile.top (h i)).2.1 = k.val) ↔ i ∈ L ∧ _
    exact and_congr_right fun v => by rw [q.step u _ v,u.head _ v]
  intro i y
  rw [← sub] at y
  rw [Level.past_lower]
  exact (u.from_old _ y.1).trans ((q.pile _ y.1).prev (u.exists_at _ y.1))

end At

theorem traverseAt (c : Level.Own x n ∧ Ordered n x) (o : Bound.Broad n x) (f : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (w : ∀ j ∈ S, At x r h (part a j) j)
    (q : ∀ j ∈ S, Past h π p j (part a j)) (l : Roll.depth z < e) :
    ∃ xs, Written n b₀ (walk e z b₀).1 xs ∧ Plain xs := by
  induction e generalizing z a p h S T b₀ r with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (h i).2.1 = 0
    · rw [Collect.done (f.quiet t)]
      exact ⟨[],.empty _ _,by simp [Plain]⟩
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := Collect.less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₂ := w j v
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t h₁ _ _ l₀ r₀ d₀ a₀ j₀ _ _ =>
      have u : AtHead z a p h S j d t := ⟨f,v,h₁,h₀,l₀,r₀,d₀⟩
      rw [Collect.step b]
      obtain ⟨xs,m₁,f₁⟩ := ih (b₀:=b₀) (u.inner a₀) j₀ (fun _ m => t₂.nextAt c d₀ a₀ m)
        (fun _ w => t₃.previous d₀ a₀ l₀ r₀ w) (by omega)
      obtain ⟨ys,m₂,f₂⟩ := ih (b₀:=push z (walk e (kids z) b₀).1) u.rest
        (fun _ h => g _ h.1) (fun _ h => w _ h.1) (fun _ h => q _ h.1) (by omega)
      refine ⟨_,(m₁.raise u).join m₂,?_⟩
      intro v₀ m
      rcases List.mem_append.mp m with y|y
      · exact f₂ v₀ y
      rcases List.mem_cons.mp y with rfl|m
      · exact t₂.wide o d₀ u.fixed
      exact f₁ _ m


theorem recordAt (c : Level.Own x n ∧ Ordered n x) (o : Bound.Broad n x)
    (t : ∀ i, TrueDepth (piles n x i)) (e : ∀ i, i ∈ L ↔ a i ∈ L)
    (d : ∀ i ∉ L, (piles n x i).2.1 = 0) (m : ∀ i, a (a i) = a i)
    (q : Roll.Shows (Roll.layer x) s p (piles n x) a)
    (y : ∀ k ∈ centers a L, Shelf s p (piles n x) k (part a k) (T k)) :
    ∃ xs, Branched.Reduce.Stack n (extract (Roll.layer x)) xs ∧ Plain xs := by
  have f (k) (_ : k ∈ centers a L) : Past (piles n x) (startPrices (piles n x) a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨t _,rfl⟩
  have v : Covers (Roll.layer x) a p (piles n x) (centers a L) := by
    refine ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,?_⟩
    intro i b
    rw [(q.saved _).height]
    exact d _ (fun h => b ⟨(e _).mp h,m i⟩)
  obtain ⟨xs,g,r⟩ := traverseAt (b₀:=Collect.start (Roll.layer x)) c o v y (fun k _ => base q k)
    f (Nat.lt_succ_self _)
  have j := g.length
  change 0+xs.length = (extract (Roll.layer x)).1 at j
  rw [Nat.zero_add] at j
  exact ⟨xs,⟨j.symm,g.has _ (.refl _)⟩,r⟩



end NR15.Mast
