// Lean compiler output
// Module: Erdos855.Exceptions
// Imports: public import Init public meta import Init public import Erdos855.Main
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_range_x27TR_go(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lp_mathlib_Nat_primeCounting(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lp_mathlib_Multiset_product___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Erdos855_Finset_Icc___at___00Erdos855_badPairs_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Erdos855_Finset_Icc___at___00Erdos855_badPairs_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Erdos855_List_filterTR_loop___at___00Multiset_filter___at___00Finset_filter___at___00Erdos855_badPairs_spec__1_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Erdos855_Multiset_filter___at___00Finset_filter___at___00Erdos855_badPairs_spec__1_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_Erdos855_Erdos855_badPairs(lean_object*);
LEAN_EXPORT lean_object* lp_Erdos855_Erdos855_badPairs___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_Erdos855_Finset_filter___at___00Erdos855_badPairs_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_Erdos855_Finset_filter___at___00Erdos855_badPairs_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Erdos855_Multiset_filter___at___00Finset_filter___at___00Erdos855_badPairs_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Erdos855_Finset_Icc___at___00Erdos855_badPairs_spec__0(lean_object* v_a_1_, lean_object* v_b_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_3_ = lean_unsigned_to_nat(1u);
v___x_4_ = lean_nat_add(v_b_2_, v___x_3_);
v___x_5_ = lean_nat_sub(v___x_4_, v_a_1_);
lean_dec(v___x_4_);
v___x_6_ = lean_nat_add(v_a_1_, v___x_5_);
v___x_7_ = lean_box(0);
v___x_8_ = l_List_range_x27TR_go(v___x_3_, v___x_5_, v___x_6_, v___x_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* lp_Erdos855_Finset_Icc___at___00Erdos855_badPairs_spec__0___boxed(lean_object* v_a_9_, lean_object* v_b_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = lp_Erdos855_Finset_Icc___at___00Erdos855_badPairs_spec__0(v_a_9_, v_b_10_);
lean_dec(v_b_10_);
lean_dec(v_a_9_);
return v_res_11_;
}
}
LEAN_EXPORT lean_object* lp_Erdos855_List_filterTR_loop___at___00Multiset_filter___at___00Finset_filter___at___00Erdos855_badPairs_spec__1_spec__1_spec__2(lean_object* v_a_12_, lean_object* v_a_13_){
_start:
{
if (lean_obj_tag(v_a_12_) == 0)
{
lean_object* v___x_14_; 
v___x_14_ = l_List_reverse___redArg(v_a_13_);
return v___x_14_;
}
else
{
lean_object* v_head_15_; lean_object* v_tail_16_; lean_object* v___x_18_; uint8_t v_isShared_19_; uint8_t v_isSharedCheck_35_; 
v_head_15_ = lean_ctor_get(v_a_12_, 0);
v_tail_16_ = lean_ctor_get(v_a_12_, 1);
v_isSharedCheck_35_ = !lean_is_exclusive(v_a_12_);
if (v_isSharedCheck_35_ == 0)
{
v___x_18_ = v_a_12_;
v_isShared_19_ = v_isSharedCheck_35_;
goto v_resetjp_17_;
}
else
{
lean_inc(v_tail_16_);
lean_inc(v_head_15_);
lean_dec(v_a_12_);
v___x_18_ = lean_box(0);
v_isShared_19_ = v_isSharedCheck_35_;
goto v_resetjp_17_;
}
v_resetjp_17_:
{
lean_object* v_fst_20_; lean_object* v_snd_21_; uint8_t v___x_22_; 
v_fst_20_ = lean_ctor_get(v_head_15_, 0);
v_snd_21_ = lean_ctor_get(v_head_15_, 1);
v___x_22_ = lean_nat_dec_le(v_snd_21_, v_fst_20_);
if (v___x_22_ == 0)
{
lean_del_object(v___x_18_);
lean_dec(v_head_15_);
v_a_12_ = v_tail_16_;
goto _start;
}
else
{
lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; uint8_t v___x_29_; 
v___x_24_ = lp_mathlib_Nat_primeCounting(v_fst_20_);
v___x_25_ = lp_mathlib_Nat_primeCounting(v_snd_21_);
v___x_26_ = lean_nat_add(v___x_24_, v___x_25_);
lean_dec(v___x_25_);
lean_dec(v___x_24_);
v___x_27_ = lean_nat_add(v_fst_20_, v_snd_21_);
v___x_28_ = lp_mathlib_Nat_primeCounting(v___x_27_);
lean_dec(v___x_27_);
v___x_29_ = lean_nat_dec_lt(v___x_26_, v___x_28_);
lean_dec(v___x_28_);
lean_dec(v___x_26_);
if (v___x_29_ == 0)
{
lean_del_object(v___x_18_);
lean_dec(v_head_15_);
v_a_12_ = v_tail_16_;
goto _start;
}
else
{
lean_object* v___x_32_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 1, v_a_13_);
v___x_32_ = v___x_18_;
goto v_reusejp_31_;
}
else
{
lean_object* v_reuseFailAlloc_34_; 
v_reuseFailAlloc_34_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_34_, 0, v_head_15_);
lean_ctor_set(v_reuseFailAlloc_34_, 1, v_a_13_);
v___x_32_ = v_reuseFailAlloc_34_;
goto v_reusejp_31_;
}
v_reusejp_31_:
{
v_a_12_ = v_tail_16_;
v_a_13_ = v___x_32_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Erdos855_Multiset_filter___at___00Finset_filter___at___00Erdos855_badPairs_spec__1_spec__1___redArg(lean_object* v_s_36_){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_37_ = lean_box(0);
v___x_38_ = lp_Erdos855_List_filterTR_loop___at___00Multiset_filter___at___00Finset_filter___at___00Erdos855_badPairs_spec__1_spec__1_spec__2(v_s_36_, v___x_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* lp_Erdos855_Erdos855_badPairs(lean_object* v_X_39_){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_40_ = lean_unsigned_to_nat(2u);
v___x_41_ = lp_Erdos855_Finset_Icc___at___00Erdos855_badPairs_spec__0(v___x_40_, v_X_39_);
lean_inc(v___x_41_);
v___x_42_ = lp_mathlib_Multiset_product___redArg(v___x_41_, v___x_41_);
v___x_43_ = lp_Erdos855_Multiset_filter___at___00Finset_filter___at___00Erdos855_badPairs_spec__1_spec__1___redArg(v___x_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* lp_Erdos855_Erdos855_badPairs___boxed(lean_object* v_X_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = lp_Erdos855_Erdos855_badPairs(v_X_44_);
lean_dec(v_X_44_);
return v_res_45_;
}
}
LEAN_EXPORT lean_object* lp_Erdos855_Finset_filter___at___00Erdos855_badPairs_spec__1___redArg(lean_object* v_s_46_){
_start:
{
lean_object* v___x_47_; 
v___x_47_ = lp_Erdos855_Multiset_filter___at___00Finset_filter___at___00Erdos855_badPairs_spec__1_spec__1___redArg(v_s_46_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* lp_Erdos855_Finset_filter___at___00Erdos855_badPairs_spec__1(lean_object* v_p_48_, lean_object* v_s_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = lp_Erdos855_Multiset_filter___at___00Finset_filter___at___00Erdos855_badPairs_spec__1_spec__1___redArg(v_s_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* lp_Erdos855_Multiset_filter___at___00Finset_filter___at___00Erdos855_badPairs_spec__1_spec__1(lean_object* v_p_51_, lean_object* v_s_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = lp_Erdos855_Multiset_filter___at___00Finset_filter___at___00Erdos855_badPairs_spec__1_spec__1___redArg(v_s_52_);
return v___x_53_;
}
}
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_Erdos855_Erdos855_Main(uint8_t builtin);
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Erdos855_Erdos855_Exceptions(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Erdos855_Erdos855_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Erdos855_Erdos855_Exceptions(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Erdos855_Erdos855_Main(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Erdos855_Erdos855_Exceptions(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Erdos855_Erdos855_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Erdos855_Erdos855_Exceptions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Erdos855_Erdos855_Exceptions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Erdos855_Erdos855_Exceptions(builtin);
}
#ifdef __cplusplus
}
#endif
