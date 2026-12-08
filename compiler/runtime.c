#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static _Noreturn void runtime_fail(const char *format, ...) {
    va_list args;
    va_start(args, format);
    fputs("UPL runtime: ", stderr);
    vfprintf(stderr, format, args);
    va_end(args);
    fputc('\n', stderr);
    fflush(stderr);
    abort();
}

typedef void *(*InitFun)(void *env);

// value is NULL until the field is initialized; afterwards it points to the boxed value.
typedef struct {
    char *name;
    void *value;
    InitFun init_fun;
} TheoryField;

typedef struct {
    TheoryField* fields;
    size_t field_count;
    void *env;
} Theory;

_Noreturn void match_failure(void) {
    runtime_fail("match error: no case applies");
}

static int compare_fields(const void *a, const void *b) {
    return strcmp(((TheoryField *)a)->name, ((TheoryField *)b)->name);
}

void* theory_create(size_t count, char *names[]) {
    Theory *theory = malloc(sizeof *theory);
    TheoryField *fields = calloc(count, sizeof *fields);
    if (!theory || !fields) {
        runtime_fail("Failed to allocate memory for theory");
    }
    theory->fields = fields;
    theory->field_count = count;
    for (size_t i = 0; i < count; i++) {
        theory->fields[i].name = names[i];
    }

    qsort(theory->fields, theory->field_count, sizeof(TheoryField), compare_fields);
    return theory;
}

static TheoryField* theory_find_field(Theory *theory, char *name) {
    TheoryField target = {.name = name};
    TheoryField *result = bsearch(&target, theory->fields, theory->field_count, sizeof(TheoryField), compare_fields);
    if (!result) {
        runtime_fail("Failed to find field '%s'", name);
    }
    return result;
}

// All fields are initialized lazily (they pass an init function that is invoked on first access to initialize the field).
// The current environment is passed to that function. Because variables in the environment may be mutated and
// initializers may use that mutated value, we invoke the init function of all fields when the instance is created, so
// they see the variables as they were when the instance was created.
void theory_finalize(Theory *theory, void *env) {
    theory->env = env;
    for (size_t i = 0; i < theory->field_count; i++) {
        TheoryField *field = &theory->fields[i];
        if (!field->value) {
            field->value = field->init_fun(env);
        }
    }
    theory->env = NULL;
}

// Passes the initializer function for a given field. This is later invoked when all fields have initialized their function.
void theory_init_field(Theory *theory, char *name, InitFun init_fun) {
    TheoryField *field = theory_find_field(theory, name);
    if (field->init_fun) {
        runtime_fail("Tried to initialize already initialized field '%s'", name);
    }
    field->init_fun = init_fun;
}

// Returns a pointer to the (boxed) value of the field
void* theory_get_field(Theory *theory, char *name) {
    TheoryField *field = theory_find_field(theory, name);
    if (!field->value) {
        // This should only ever happen inside of `theory_finalize`. In that case environment should still be set in
        // the theory and the init_fun should already be set.
        if (!theory->env) {
            runtime_fail("Tried to initialize field '%s' before/after theory finalization", name);
        }
        if (!field->init_fun) {
            runtime_fail("Tried to access uninitialized field '%s'", name);
        }
        field->value = field->init_fun(theory->env);
    }
    return field->value;
}
