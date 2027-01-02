import NR15.Root.FindLast

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

abbrev Page := Window × Clan
abbrev Scan := ℕ × Door × Page × ℕ × ℕ
def Inspect (x : Scan) : Viewport × ℕ :=
  let w := x.2.2.1
  ((pane x.1 x.2.1 w.1 x.2.2.2.1 (before w.1 x.2.2.2.2),w.2,true,0),w.1.2.1+1)

def extract (x : Viewport) : Page × ℕ := ((x.1.2.2.1,x.2.1),x.2.2.2)

def locate (F : Type) [Field F] [DecidableEq F] : Job F Scan (Page × ℕ) :=
  (Job.step Inspect (by circuit)).seq
    (((shift F).loop go (by circuit)).seq (Job.step extract (by circuit)))

structure Survey (S : Finset ℕ) (h : ℕ) (v : ℕ → ℕ) (x : Page) (c : ℕ) : Prop where
  ok : Windows S x.1
  endAt : S.card ≤ x.1.2.1
  data : ∃ u, Quiet S h v u x.2 ∧ capacity S u = c

variable {x : Page} {c : ℕ}

theorem Survey.extend (q : Survey S h v x c) (f : Coarsens S v w) :
    Survey S h w x c := by
  obtain ⟨u,t,r⟩ := q.data
  exact ⟨q.ok,q.endAt,_,t.extend f,r⟩

theorem Survey.locate (q : Survey S h v x c) (G : Shows S h g v) (p n : ℕ) :
    ∃ y j t b, (Index.locate F).Runs (h,g,x,p,n) (y,j) t ∧
      Survey S h v y b ∧ Last (S.filter fun i => v i ≠ p) n j ∧
      t + (h+1)*b ≤ (h+1)*(c+2) := by
  obtain ⟨u,r,rfl⟩ := q.data
  obtain ⟨d,w,j,k,a,l,m,f⟩ := findLast (F:=F) G q.ok p (q.ok n) r
  have lim : k ≤ x.1.2.1+1 := by
    have q₁ : capacity S u ≤ S.card := card_image_le
    have q₂ := q.endAt
    omega
  have e : (h+1)*k + 1 + (h+1)*capacity S w ≤ (h+1)*(capacity S u+2) := by
    rw [show capacity S u + 2 = capacity S w + k + 1 by omega]
    nlinarith
  exact ⟨(x.1,d),j,(h+1)*k+1,_,⟨_,⟨rfl,Nat.succ_pos _⟩,
    (_,d,false,j),⟨rfl,_,_,a,lim,le_rfl⟩,⟨rfl,Nat.succ_pos _⟩⟩,
    ⟨q.ok,q.endAt,w,l,rfl⟩,m,e⟩

end NR15.Root.Index
