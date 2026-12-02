import Binary60.Intersections
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

noncomputable def pointCut {n} (C : BinaryCode n) (p : Fin n) :=
  cut C (Submodule.span F {lincol C p})

private theorem span_one {V : Type*} [AddCommGroup V] [Module F V] (a x : V) :
    x∈Submodule.span F {a} ↔ x=0 ∨ x=a := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r,rfl⟩
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) r with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨0,zero_smul _ _⟩
    · exact ⟨1,one_smul _ _⟩

theorem point_projection {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (p : Fin 60) :
    let R := pointCut C p
    rank R=7 ∧ effective R=59 ∧ dup R (active R)=valency C p := by
  let L := lincol C
  let W := Submodule.span F {L p}
  let R := cut C W
  obtain ⟨fu,pr⟩ := projective hk hd
  have inj : Function.Injective L := by intro a b eq; apply pr; ext x; exact DFunLike.congr_fun eq x
  have nz (x) : L x≠0 := by intro e; apply fu x; ext c; exact DFunLike.congr_fun e c
  have r := rank_cut C W
  have l := cut_length C W
  have dim : Module.finrank F W=1 := finrank_span_singleton (nz p)
  have mem (u) : L u∈W ↔ u=p := by simp [W,span_one,inj.eq_iff,nz]
  have sites : (Finset.univ.filter (fun i => lincol C i∈W))={p} := by ext u; simp [←mem,L]
  rw [dim,hk] at r; rw [sites,Finset.card_singleton] at l
  refine ⟨by change rank (cut C W)=7; omega,by change effective (cut C W)=59; omega,?_⟩
  have act : active R=Finset.univ.filter (fun u => u≠p) := by
    ext u; simp only [R,cut_active,Finset.mem_filter,Finset.mem_univ,true_and]; exact not_congr (mem u)
  change dup R (active R)=valency C p
  simp only [dup,dupSet,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    Finset.sum_product,valency,pencil,Fintype.sum_prod_type,act,Finset.sum_filter]
  have neq (a b) (h : a≠b) : L a+L b≠0 := by
    intro he; apply h; apply inj; ext x
    exact (by decide : ∀ u v:F, u+v=0 → u=v) _ _ (DFunLike.congr_fun he x)
  have no (a) : L p+L a≠L p := by intro e; apply nz a; exact add_left_cancel (e.trans (add_zero _).symm)
  apply Finset.sum_congr rfl; intro u _
  by_cases up : u=p
  · subst u
    simp [no,L]
  rw [if_pos up]
  apply Finset.sum_congr rfl; intro v _
  change (if v≠p then (if u<v ∧ column (cut C W) u=column (cut C W) v then 1 else 0) else 0) = (if u<v ∧ L u+L v=L p then (1:ℤ) else 0)
  rw [cut_equal]
  by_cases vp : v=p
  · subst v; simp [add_comm (L u),no,L] 
  by_cases uv : u<v
  · simp [vp,uv,W,span_one,neq u v (ne_of_lt uv),L]
  · simp [vp,uv]

theorem point_moment {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) (p : Fin 60) :
    let R := pointCut C p
    A R 2+3*A R 3+6*A R 4=16+2*valency C p := by
  let R := pointCut C p
  obtain ⟨r,l,dp⟩ := point_projection hk hd p
  change rank R=7 at r
  change effective R=59 at l
  change dup R (active R)=valency C p at dp
  have hs : ∀ x:R,hammingNorm x.val∈({0,28,32,36,40,44}:Finset ℕ) := by
    rintro ⟨_,x,h,rfl⟩; exact support_of_four hk hd four x
  let ws : Finset ℕ := {0,28,32,36,40,44}
  have tab (v : ℕ → ℤ) : ∑ w∈ws,v w=v 0+v 28+v 32+v 36+v 40+v 44 := by simp [ws,add_assoc]
  have a := count_total R ws hs
  have b := mean_weight R
  have c := signed_second R (active R)
  simp_rw [active_signed,l] at c
  norm_num1 at c
  have card : Fintype.card R=128 := by rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F R=7 from r]; decide
  rw [tab,r,count_zero] at a
  rw [sum_on_weights R ws hs (fun w => (w:ℤ)),tab,card,l,count_zero] at b
  rw [sum_on_weights R ws hs (fun w => (59-2*(w:ℤ))^2),tab,active_card,l,r,count_zero,dp] at c
  change (wordCount R 36:ℤ)+3*wordCount R 40+6*wordCount R 44=16+2*valency C p
  norm_num1 at a b c
  omega
end Binary60
