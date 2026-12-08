// Lean compiler output
// Module: Erdos855
// Imports: public import Init public meta import Init public import Erdos855.Defs public import Erdos855.LogIntegral public import Erdos855.Core public import Erdos855.Main public import Erdos855.Exceptions public import Erdos855.Variants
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
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_Erdos855_Erdos855_Defs(uint8_t builtin);
lean_object* runtime_initialize_Erdos855_Erdos855_LogIntegral(uint8_t builtin);
lean_object* runtime_initialize_Erdos855_Erdos855_Core(uint8_t builtin);
lean_object* runtime_initialize_Erdos855_Erdos855_Main(uint8_t builtin);
lean_object* runtime_initialize_Erdos855_Erdos855_Exceptions(uint8_t builtin);
lean_object* runtime_initialize_Erdos855_Erdos855_Variants(uint8_t builtin);
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Erdos855_Erdos855(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Erdos855_Erdos855_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Erdos855_Erdos855_LogIntegral(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Erdos855_Erdos855_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Erdos855_Erdos855_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Erdos855_Erdos855_Exceptions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Erdos855_Erdos855_Variants(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Erdos855_Erdos855(uint8_t builtin) {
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
lean_object* initialize_Erdos855_Erdos855_Defs(uint8_t builtin);
lean_object* initialize_Erdos855_Erdos855_LogIntegral(uint8_t builtin);
lean_object* initialize_Erdos855_Erdos855_Core(uint8_t builtin);
lean_object* initialize_Erdos855_Erdos855_Main(uint8_t builtin);
lean_object* initialize_Erdos855_Erdos855_Exceptions(uint8_t builtin);
lean_object* initialize_Erdos855_Erdos855_Variants(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Erdos855_Erdos855(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Erdos855_Erdos855_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Erdos855_Erdos855_LogIntegral(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Erdos855_Erdos855_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Erdos855_Erdos855_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Erdos855_Erdos855_Exceptions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Erdos855_Erdos855_Variants(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Erdos855_Erdos855(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Erdos855_Erdos855(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Erdos855_Erdos855(builtin);
}
#ifdef __cplusplus
}
#endif
