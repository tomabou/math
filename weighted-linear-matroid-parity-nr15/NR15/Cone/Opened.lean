import NR15.Firth.Opened
import NR15.Root.HiOld
import NR15.Mast.Stature
import NR15.Contact.Fit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false


open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest NR53.Phys.Bands
variable [NeZero n] {N H D₁ M₀ H₀ : ℕ}
set_option maxHeartbeats 1700000 in
theorem opened (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (h : z.1.1.1.1.1 = n) (g₀ : anchored z) (g₁ : Rounds.Summed z)
    (q₁ : Bar.Room n z.1.1.1.1.2 b D₁ N H)
    (q₂ : Bar.Count n N 0 (Branched.start z 0))
    (t₀ : Flag.Aux.tall H₀ M₀ b D₁ n (Branched.start z 0)) (w₀ : 0 < H₀) :
    Firth.Opened n z.1.1.1.1.2 b D₁ N H (Branched.start z 0) x := by
  obtain ⟨m,τ,C,s,g,b,_,t⟩ := a₀.shared
  have o : m = n := g.filed.length.symm.trans h
  subst m
  obtain ⟨N₀,U,H',i,j,D,R,P,y,a,c,k⟩ := a₀.ready
  have u : N₀ = n := k.length.symm.trans h
  subst N₀
  have q := k.stack.root.data
  have v₀ := g.filed.trace
  have sep : Separate (Set.range (Branched.layout τ).leg) (currentPin n (Branched.start z 0))
      (piles n (Branched.start z 0)) := by
    refine ⟨?_,g.flat_other k⟩
    rw [(Phys.printed q).1]
    intro i
    rw [g.real_part k,g.real_part k,Wedge.home,R.own]
  have r₀ := painted_chart g.filed t
  have d : Graded C (Repair.shade n (Branched.start z 0)) Bool.not := by
    obtain ⟨_,_,_,u',_⟩ := b.form
    have y₀ : readColors n x = _ := funext u'.color
    rw [← t.fields,← r₀,y₀,same_board u']
    exact u'.graded
  obtain ⟨p₀,G,M,e₀,q₀,_⟩ := from_stack k.stack v₀.physical v₀.depth sep g.base.alt d
  have y' : Quotes.Exact z.1.1.1.1.1 (Branched.start z 0) x.2 := a₀.split
  have snd := Rounds.key_sound a₀.ready g₀
  have lim := (a₀.organized g₀).2.2
  have col := (Restart.original_color a₀ g₀).1
  rw [h] at y' snd lim col
  have tall₀ := Mast.measured g k snd t₀ w₀ (Contact.parity g.filed t)
  have u₁ : runsReady (deposit (Branched.start z 0)) := a₀.reader_ready g₁
  have h₂ : (Repair.printed (Branched.start z 0)).1.2 = z.1.1.1.1.2 := rfl
  obtain ⟨_,m⟩ := Middle.detach q.length p₀ e₀ sep (funext y') r₀ (t.fields.trans q₀)
  have tw : Branched.Twin (layout τ) (shades n x) := t.axes.symm ▸ t.pair
  obtain ⟨_,⟨_,m'⟩,_,peel,_⟩ := Middle.strip m b tw
  have key := keyed m'.tags p₀
  obtain ⟨_,_,_,v₂,_⟩ := Middle.normalize m' tw key
  exact ⟨lim,q₁,q₂,read_shape b col,
    after_reader q.length u₁ col lim (posted_colors r₀ h₂) m' tw v₂ peel,
    tall₀,peel,_,_,_,v₂⟩


end NR15.Cone
